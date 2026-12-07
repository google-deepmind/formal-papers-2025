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

public import Papers.arxiv_2512_23807.WaveHilbert

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Initial Velocity Trace and $L^2(0, T)$ Test Extension

This module defines the weak homogeneous initial velocity condition `HasZeroInitVelocity`
($\partial_t v(\cdot, 0) = 0$ in $[H^1_0(\Omega)]'$) from Section 3 of Marco Zank's paper
(`arXiv:2512.23807v2`, `zank.tex`, lines 132–134), extends
`HasZeroInitVelocity v 0` from smooth temporal test functions with $\eta(T) = 0$ to arbitrary
$g \in L^2(0, T)$ via backward primitives `tailInt`, and proves the Fubini triangular symmetry
identities used in the unconditional Lions–Magenes uniqueness proof.

## Main declarations

* `Papers.«arxiv-2512.23807».HasZeroInitVelocity`,
  `Papers.«arxiv-2512.23807».hasZeroInitVelocity_iff`,
  `Papers.«arxiv-2512.23807».hasZeroInitVelocity_zero`,
  `Papers.«arxiv-2512.23807».HasZeroInitVelocity.add`,
  `Papers.«arxiv-2512.23807».HasZeroInitVelocity.smul`,
  `Papers.«arxiv-2512.23807».hasZeroInitVelocity_of_isWaveH1Solution`: weak homogeneous initial
  velocity condition $\partial_t v(\cdot, 0) = 0$.
* `Papers.«arxiv-2512.23807».tailInt`, `Papers.«arxiv-2512.23807».gradSlice`,
  `Papers.«arxiv-2512.23807».test_l2_of_hasZeroInitVelocity_zero`: extension of
  `HasZeroInitVelocity v 0` to $L^2(0, T)$ backward primitives.
* `Papers.«arxiv-2512.23807».two_mul_integral_lt_inner_eq_norm_sq`,
  `Papers.«arxiv-2512.23807».two_mul_integral_mul_intervalIntegral_eq_sq`: Fubini symmetry
  identities for Bochner and scalar integrals on $(0, s)$.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 3, weak initial velocity trace $\partial_t v(\cdot, 0) = 0$ (lines 132–134)

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section InitVelocity

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Weak homogeneous initial velocity condition $\partial_t v(\cdot, 0) = 0$ in $[H^1_0(\Omega)]'$
for $v \in H^1(Q)$ with $\square v = f \in L^2(Q)$ (`zank.tex`, lines 132–134):
for every spatial test function $\psi \in H^1_0(\Omega)$ and temporal test function $\eta \in
C^1(\mathbb{R})$ with $\eta(T) = 0$,
$-\langle \partial_t v, \partial_t(\psi \otimes \eta) \rangle_{L^2(Q)} +
\langle \nabla_x v, \nabla_x(\psi \otimes \eta) \rangle_{L^2(Q)^d} =
\langle f, \psi \otimes \eta \rangle_{L^2(Q)}$. -/
def HasZeroInitVelocity (v : H1Cylinder Omega T) (f : L2Cylinder Omega T) : Prop :=
  ∀ (ψ : H10Spatial Omega) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η), η T = 0 →
    -⟪cylDt v, cylDt (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ +
      ⟪cylGradX v, cylGradX (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ =
    ⟪f, cylVal (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ

theorem hasZeroInitVelocity_iff (v : H1Cylinder Omega T) (f : L2Cylinder Omega T) :
    HasZeroInitVelocity v f ↔
      ∀ (ψ : H10Spatial Omega) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η), η T = 0 →
        -⟪cylDt v, cylDt (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ +
          ⟪cylGradX v, cylGradX (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ =
        ⟪f, cylVal (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ :=
  Iff.rfl

theorem hasZeroInitVelocity_zero :
    HasZeroInitVelocity (0 : H1Cylinder Omega T) 0 := by
  intro ψ η hη _
  simp only [cylDt_zero, cylGradX_zero, inner_zero_left, neg_zero, add_zero]

theorem HasZeroInitVelocity.add {v₁ v₂ : H1Cylinder Omega T} {f₁ f₂ : L2Cylinder Omega T}
    (h₁ : HasZeroInitVelocity v₁ f₁) (h₂ : HasZeroInitVelocity v₂ f₂) :
    HasZeroInitVelocity (v₁ + v₂) (f₁ + f₂) := by
  intro ψ η hη hηT
  have e1 := h₁ ψ η hη hηT
  have e2 := h₂ ψ η hη hηT
  simp only [cylDt_add, cylGradX_add, inner_add_left]
  linarith

theorem HasZeroInitVelocity.smul (c : ℝ) {v : H1Cylinder Omega T} {f : L2Cylinder Omega T}
    (h : HasZeroInitVelocity v f) :
    HasZeroInitVelocity (c • v) (c • f) := by
  intro ψ η hη hηT
  have e := h ψ η hη hηT
  simp only [cylDt_smul, cylGradX_smul, inner_smul_left, starRingEnd_apply, star_trivial]
  calc -(c * ⟪cylDt v, cylDt (ofSpatialTemporal ψ η hη)⟫_ℝ) +
        c * ⟪cylGradX v, cylGradX (ofSpatialTemporal ψ η hη)⟫_ℝ
      = c * (-⟪cylDt v, cylDt (ofSpatialTemporal ψ η hη)⟫_ℝ +
          ⟪cylGradX v, cylGradX (ofSpatialTemporal ψ η hη)⟫_ℝ) := by ring
    _ = c * ⟪f, cylVal (ofSpatialTemporal ψ η hη)⟫_ℝ := by rw [e]

/-- Every solution $u \in H^{1,1}_{0;0,}(Q)$ of the standard $H^1$ variational formulation
`IsWaveH1Solution f u` (`zank:einf:VFH1`) satisfies the homogeneous initial velocity condition
$\partial_t u(\cdot, 0) = 0$. -/
theorem hasZeroInitVelocity_of_isWaveH1Solution (hT : 0 < T)
    {f : L2Cylinder Omega T} {u : H11InitZero Omega T} (hu : IsWaveH1Solution f u) :
    HasZeroInitVelocity u.toH1 f := by
  rw [isWaveH1Solution_iff] at hu
  intro ψ η hη hηT
  let w : H11TermZero Omega T :=
    ⟨⟨ofSpatialTemporal (T := T) ψ η hη,
      mem_h11TermZeroSubmodule_ofSpatialTemporal hT ψ η hη hηT⟩⟩
  simpa only [aH1_def, H11TermZero.toH1_mk, w] using hu w

/-! ### 1D Test Density and Tail Integration on $(0, T)$ -/

private lemma denseRange_testFunctionLpₗ_Ioo (T : ℝ) :
    DenseRange (testFunctionLpₗ (volume : Measure ℝ) ⟨Ioo 0 T, isOpen_Ioo⟩ 2) := by
  let ΩT : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  change Dense ((LinearMap.range
    (testFunctionLpₗ (volume : Measure ℝ) ΩT 2) :
      Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 T)))) :
      Set (Lp ℝ 2 (volume.restrict (Ioo 0 T))))
  refine Submodule.dense_iff_topologicalClosure_eq_top.2 ?_
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  have hae0 : ∀ᵐ t ∂volume, t ∈ (Ioo 0 T : Set ℝ) → g t = 0 := by
    refine _root_.IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp g).integrable one_le_two).locallyIntegrable) fun η hη hηc hηs ↦ ?_
    let ψ₀ : 𝓓(ΩT, ℝ) := ⟨η, hη, hηc, hηs⟩
    have horth : ⟪testFunctionLp (mu := volume) (Omega := ΩT) 2 ψ₀, g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ g).1 hg _ (Submodule.le_topologicalClosure _
        ⟨ψ₀, testFunctionLpₗ_apply (mu := volume) (Omega := ΩT) 2 ψ₀⟩)
    rw [L2.inner_def] at horth
    change ∫ t in Ioo 0 T,
      ⟪(testFunctionLp (mu := volume) (Omega := ΩT) 2 ψ₀) t, g t⟫_ℝ = 0 at horth
    have hcomp_zero : ∀ t ∉ (Ioo 0 T : Set ℝ), η t • g t = 0 := fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hηs hm), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_zero]
    have hae_ip : (fun t ↦ η t • g t) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
        ⟪(testFunctionLp (mu := volume) (Omega := ΩT) 2 ψ₀) t, g t⟫_ℝ :=
      (testFunctionLp_apply_ae (mu := volume) (Omega := ΩT) 2 ψ₀).mono fun _ ht ↦ by
        dsimp only at ht ⊢
        rw [ht, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
        rfl
    rw [integral_congr_ae hae_ip, horth]
  rw [Lp.ext_iff]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 hae0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T))] with t ht h0
  rw [ht, h0, Pi.zero_apply]

private def testBackPrim (T : ℝ) (φ : 𝓓(⟨Ioo 0 T, isOpen_Ioo⟩, ℝ)) (t : ℝ) : ℝ :=
  ∫ τ in T..t, (φ : ℝ → ℝ) τ

private lemma testBackPrim_term (T : ℝ) (φ : 𝓓(⟨Ioo 0 T, isOpen_Ioo⟩, ℝ)) :
    testBackPrim T φ T = 0 := by
  simp [testBackPrim]

private lemma hasDerivAt_testBackPrim (T : ℝ) (φ : 𝓓(⟨Ioo 0 T, isOpen_Ioo⟩, ℝ)) (t : ℝ) :
    HasDerivAt (testBackPrim T φ) ((φ : ℝ → ℝ) t) t := by
  have hi : IntervalIntegrable (φ : ℝ → ℝ) volume T t := φ.continuous.intervalIntegrable T t
  exact intervalIntegral.integral_hasDerivAt_right hi
    (φ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    φ.continuous.continuousAt

private lemma contDiff_testBackPrim (T : ℝ) (φ : 𝓓(⟨Ioo 0 T, isOpen_Ioo⟩, ℝ)) :
    ContDiff ℝ 1 (testBackPrim T φ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_testBackPrim T φ t).differentiableAt, ?_⟩
  have hdrv : deriv (testBackPrim T φ) = (φ : ℝ → ℝ) :=
    funext fun t ↦ (hasDerivAt_testBackPrim T φ t).deriv
  rw [hdrv]
  exact φ.continuous

/-- Backward tail integral $\int_t^T g(\tau)\,d\tau$ on $(0, T)$ for $g \in L^2(0, T)$. -/
def tailInt (T : ℝ) (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (t : ℝ) : ℝ :=
  ∫ τ in Ioo t T, g τ

theorem tailInt_def (T : ℝ) (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (t : ℝ) :
    tailInt T g t = ∫ τ in Ioo t T, g τ := by
  rw [tailInt]

private lemma testBackPrim_eq_neg_tailInt {φ : 𝓓(⟨Ioo 0 T, isOpen_Ioo⟩, ℝ)}
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    testBackPrim T φ t =
      -tailInt T (testFunctionLp (mu := volume) (Omega := ⟨Ioo 0 T, isOpen_Ioo⟩) 2 φ) t := by
  have hae : (testFunctionLp (mu := volume) (Omega := ⟨Ioo 0 T, isOpen_Ioo⟩) 2 φ : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo t T)] (φ : ℝ → ℝ) :=
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1.le) le_rfl))
      (testFunctionLp_apply_ae (mu := volume) (Omega := ⟨Ioo 0 T, isOpen_Ioo⟩) 2 φ)
  rw [testBackPrim, intervalIntegral.integral_symm,
    intervalIntegral.integral_of_le ht.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    tailInt, integral_congr_ae hae]

private lemma aestronglyMeasurable_tailInt
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (tailInt T g) (volume.restrict (Ioo 0 T)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let g_ext : ℝ → ℝ := (Ioo 0 T).indicator (g : ℝ → ℝ)
  have hg_int : Integrable g_ext volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 ((Lp.memLp g).integrable one_le_two)
  let F : ℝ → ℝ := fun t ↦ (∫ τ in (0 : ℝ)..T, g_ext τ) - ∫ τ in (0 : ℝ)..t, g_ext τ
  have hF_cont : Continuous F :=
    continuous_const.sub
      ((intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable)) 0)
  refine hF_cont.aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := t) (c := T) hg_int.intervalIntegrable hg_int.intervalIntegrable
  have hsub : ∫ τ in t..T, g_ext τ = tailInt T g t := by
    rw [intervalIntegral.integral_of_le ht.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      tailInt]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    exact Set.indicator_of_mem (⟨ht.1.trans hτ.1, hτ.2⟩ : τ ∈ Ioo 0 T) _
  dsimp only [F]
  rw [← hadj, hsub]
  ring

private lemma abs_tailInt_le
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    |tailInt T g t| ≤ Real.sqrt T * ‖g‖ := by
  let μT := volume.restrict (Ioo 0 T)
  let ind_fn : ℝ → ℝ := Set.indicator (Ioo t T) (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable ind_fn μT :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioo
  have hind_mem : MemLp ind_fn 2 μT := by
    rw [memLp_two_iff_integrable_sq_norm hind_int.1]
    have hsq : (fun s ↦ ‖ind_fn s‖ ^ 2) = ind_fn := by
      ext s; by_cases hs : s ∈ Ioo t T <;> simp [ind_fn, hs]
    rw [hsq]; exact hind_int
  let indL2 : Lp ℝ 2 μT := hind_mem.toLp ind_fn
  have hint_eq : tailInt T g t = ⟪indL2, g⟫_ℝ := by
    have hsub : tailInt T g t = ∫ τ in Ioo 0 T, ind_fn τ * g τ := by
      rw [tailInt, ← integral_indicator measurableSet_Ioo]
      conv_rhs => rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
      by_cases hτ : τ ∈ Ioo t T
      · have hτT : τ ∈ Ioo 0 T := ⟨ht.1.trans hτ.1, hτ.2⟩
        simp [ind_fn, hτ, hτT]
      · by_cases hτT : τ ∈ Ioo 0 T <;> simp [ind_fn, hτ, hτT]
    rw [hsub, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hind_mem.coeFn_toLp] with τ hτ
    rw [hτ, RCLike.inner_apply, conj_trivial, mul_comm]
  have hind_norm : ‖indL2‖ ^ 2 = T - t := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have h1 : ∫ τ in Ioo 0 T, ‖indL2 τ‖ ^ 2 = ∫ τ in Ioo t T, (1 : ℝ) := by
      have h2 : ∫ τ in Ioo 0 T, ind_fn τ = ∫ τ in Ioo t T, (1 : ℝ) := by
        rw [← integral_indicator measurableSet_Ioo]
        conv_rhs => rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
        by_cases hτ : τ ∈ Ioo t T
        · have hτT : τ ∈ Ioo 0 T := ⟨ht.1.trans hτ.1, hτ.2⟩
          simp [ind_fn, hτ, hτT]
        · by_cases hτT : τ ∈ Ioo 0 T <;> simp [ind_fn, hτ, hτT]
      rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [hind_mem.coeFn_toLp] with τ hτ
      rw [hτ, Real.norm_eq_abs, sq_abs]
      by_cases hτ' : τ ∈ Ioo t T <;> simp [ind_fn, hτ']
    rw [h1, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 ht.2.le), smul_eq_mul, mul_one]
  have hnorm_le : ‖indL2‖ ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (norm_nonneg indL2), hind_norm]
    exact Real.sqrt_le_sqrt (by linarith [ht.1])
  rw [hint_eq]
  exact (abs_real_inner_le_norm indL2 g).trans
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg g))

/-! ### Spatial Gradient Slices and Extension of `HasZeroInitVelocity` to $L^2(0, T)$ -/

/-- Spatial gradient pairing slice $t \mapsto \int_\Omega \langle \nabla_x v(x, t), \nabla \psi(x)
\rangle\,dx$ for $v \in H^1(Q)$ and $\psi \in H^1_0(\Omega)$. -/
def gradSlice (v : H1Cylinder Omega T) (ψ : H10Spatial Omega) (t : ℝ) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
    ⟪cylGradX v (cylCoord x t), W1p.gradient (ψ : W1p volume Omega 2) x⟫_ℝ

theorem gradSlice_def (v : H1Cylinder Omega T) (ψ : H10Spatial Omega) (t : ℝ) :
    gradSlice v ψ t = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ⟪cylGradX v (cylCoord x t), W1p.gradient (ψ : W1p volume Omega 2) x⟫_ℝ := by
  rw [gradSlice]

private lemma integrable_prod_gradSlice (v : H1Cylinder Omega T) (ψ : H10Spatial Omega) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ⟪cylGradX v (cylCoord q.1 q.2), W1p.gradient (ψ : W1p volume Omega 2) q.1⟫_ℝ)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  have hv_mem : MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ cylGradX v (cylCoord q.1 q.2)) 2
      (μΩ.prod μT) := by
    refine ((Lp.memLp (cylGradX v)).comp_measurePreserving hmp).ae_eq (Eventually.of_forall ?_)
    intro q; simp [Function.comp_apply, cylCoordMeasurableEquiv_apply]
  have hψ_mem : MemLp
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ W1p.gradient (ψ : W1p volume Omega 2) q.1) 2
      (μΩ.prod μT) := by
    have hae : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ W1p.gradient (ψ : W1p volume Omega 2) q.1)
        (μΩ.prod μT) :=
      (Lp.aestronglyMeasurable (W1p.gradient (ψ : W1p volume Omega 2))).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    rw [memLp_two_iff_integrable_sq_norm hae]
    have h1d : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μT :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    simpa only [mul_one] using
      Integrable.mul_prod (Lp.memLp (W1p.gradient (ψ : W1p volume Omega 2))).norm.integrable_sq h1d
  have hmeas : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ⟪cylGradX v (cylCoord q.1 q.2), W1p.gradient (ψ : W1p volume Omega 2) q.1⟫_ℝ)
      (μΩ.prod μT) :=
    (hv_mem.aestronglyMeasurable.inner hψ_mem.aestronglyMeasurable)
  have hbound : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖cylGradX v (cylCoord q.1 q.2)‖ * ‖W1p.gradient (ψ : W1p volume Omega 2) q.1‖)
      (μΩ.prod μT) :=
    hv_mem.norm.integrable_mul hψ_mem.norm
  refine hbound.mono' hmeas (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

theorem integrableOn_gradSlice (v : H1Cylinder Omega T) (ψ : H10Spatial Omega) :
    IntegrableOn (gradSlice v ψ) (Ioo 0 T) volume :=
  (integrable_prod_gradSlice v ψ).integral_prod_right

private lemma integral_cylGradX_ofSpatialTemporal_eq (v : H1Cylinder Omega T)
    (ψ : H10Spatial Omega) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) :
    ⟪cylGradX v, cylGradX (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ =
      ∫ t in Ioo 0 T, gradSlice v ψ t * η t := by
  let w := ofSpatialTemporal (T := T) ψ η hη
  rw [L2.inner_def]
  have hae_Q : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪cylGradX v p, cylGradX w p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)] fun p ↦ η (cylTimePart p) *
        ⟪cylGradX v p, W1p.gradient (ψ : W1p volume Omega 2) (cylSpacePart p)⟫_ℝ := by
    filter_upwards [cylGradX_ofSpatialTemporal_ae (T := T) ψ η hη] with p hp
    rw [hp, real_inner_smul_right]
  rw [integral_congr_ae hae_Q, setIntegral_spaceTimeCylinder_eq_prod, parabolicCylinderMeasure_def]
  have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      η q.2 * ⟪cylGradX v (cylCoord q.1 q.2), W1p.gradient (ψ : W1p volume Omega 2) q.1⟫_ℝ)
      ((volume.restrict (Omega : Set _)).prod (volume.restrict (Ioo 0 T))) := by
    let M : ℝ := sSup ((fun t ↦ ‖η t‖) '' Icc (min 0 T) (max 0 T))
    have hbdd : ∀ᵐ q ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T)), ‖η q.2‖ ≤ M := by
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (Omega.isOpen.measurableSet.prod measurableSet_Ioo)).2
        (Eventually.of_forall fun ⟨x, t⟩ hxt ↦ ?_)
      have ht : t ∈ Icc (min 0 T) (max 0 T) :=
        ⟨(min_le_left 0 T).trans hxt.2.1.le, hxt.2.2.le.trans (le_max_right 0 T)⟩
      exact le_csSup (isCompact_Icc.bddAbove_image hη.continuous.norm.continuousOn)
        (mem_image_of_mem _ ht)
    have hmeas : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η q.2)
        ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
          (volume.restrict (Ioo 0 T))) :=
      hη.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    simpa only [mul_comm] using (integrable_prod_gradSlice v ψ).bdd_mul hmeas hbdd
  simp only [cylTimePart_cylCoord, cylSpacePart_cylCoord]
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [gradSlice]
  rw [MeasureTheory.integral_const_mul, mul_comm]

private lemma integral_cylDt_ofSpatialTemporal_eq (v : H1Cylinder Omega T)
    (ψ : H10Spatial Omega) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) :
    ⟪cylDt v, cylDt (ofSpatialTemporal (T := T) ψ η hη)⟫_ℝ =
      ∫ t in Ioo 0 T,
        cylTimeCoeff (cylDt v) (W1p.value (ψ : W1p volume Omega 2)) t * deriv η t := by
  rw [L2.inner_def]
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ⟪cylDt v p, cylDt (ofSpatialTemporal (T := T) ψ η hη) p⟫_ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      fun p ↦ cylDt v p * deriv η (cylTimePart p) *
        (W1p.value (ψ : W1p volume Omega 2)) (cylSpacePart p) := by
    filter_upwards [cylDt_ofSpatialTemporal_ae (T := T) ψ η hη] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae hae,
    integral_cyl_mul_time_spatial (cylDt v) (W1p.value (ψ : W1p volume Omega 2))
      (hη.continuous_deriv le_rfl)]

theorem memLp_gradSlice_and_sq_le (v : H1Cylinder Omega T) (ψ : H10Spatial Omega) :
    MemLp (gradSlice v ψ) 2 (volume.restrict (Ioo 0 T)) ∧
      ∫ t in Ioo 0 T, (gradSlice v ψ t) ^ 2 ≤
        ‖W1p.gradient (ψ : W1p volume Omega 2)‖ ^ 2 * ‖cylGradX v‖ ^ 2 := by
  let μΩ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := (measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmp
  have hv_mem : MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ cylGradX v (cylCoord q.1 q.2)) 2
      (μΩ.prod μT) := by
    refine ((Lp.memLp (cylGradX v)).comp_measurePreserving hmp).ae_eq (Eventually.of_forall ?_)
    intro q; simp [Function.comp_apply, cylCoordMeasurableEquiv_apply]
  have hv_sq_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖cylGradX v (cylCoord q.1 q.2)‖ ^ 2) (μΩ.prod μT) :=
    hv_mem.norm.integrable_sq
  have hslice_mem : ∀ᵐ t ∂μT, MemLp (fun x ↦ cylGradX v (cylCoord x t)) 2 μΩ := by
    filter_upwards [(MemLp.aestronglyMeasurable hv_mem).prodMk_right, hv_sq_int.prod_left_ae]
      with t hmt hit
    rw [memLp_two_iff_integrable_sq_norm hmt]
    exact hit
  have hpointwise : ∀ᵐ t ∂μT,
      (gradSlice v ψ t) ^ 2 ≤ ‖W1p.gradient (ψ : W1p volume Omega 2)‖ ^ 2 *
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖cylGradX v (cylCoord x t)‖ ^ 2 := by
    filter_upwards [hslice_mem] with t hvt
    let gt : Lp (EuclideanSpace ℝ (Fin d)) 2 μΩ := hvt.toLp _
    let gψ : Lp (EuclideanSpace ℝ (Fin d)) 2 μΩ := W1p.gradient (ψ : W1p volume Omega 2)
    have hcoeff : gradSlice v ψ t = ⟪gt, gψ⟫_ℝ := by
      rw [L2.inner_def, gradSlice]
      refine integral_congr_ae ?_
      filter_upwards [hvt.coeFn_toLp] with x hx
      rw [hx]
    have hcs : (gradSlice v ψ t) ^ 2 ≤ ‖gt‖ ^ 2 * ‖gψ‖ ^ 2 := by
      rw [hcoeff, ← sq_abs]
      calc |⟪gt, gψ⟫_ℝ| ^ 2 ≤ (‖gt‖ * ‖gψ‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm gt gψ) 2
        _ = ‖gt‖ ^ 2 * ‖gψ‖ ^ 2 := by ring
    have hgt_norm : ‖gt‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖cylGradX v (cylCoord x t)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hvt.coeFn_toLp] with x hx
      rw [hx]
    rw [hgt_norm] at hcs
    linarith [hcs]
  have houter_int : Integrable (fun t ↦ ‖W1p.gradient (ψ : W1p volume Omega 2)‖ ^ 2 *
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ‖cylGradX v (cylCoord x t)‖ ^ 2) μT :=
    (hv_sq_int.integral_prod_right).const_mul _
  have hmeas : AEStronglyMeasurable (gradSlice v ψ) μT :=
    (integrableOn_gradSlice v ψ).aestronglyMeasurable
  have hint_sq : Integrable (fun t ↦ (gradSlice v ψ t) ^ 2) μT := by
    refine houter_int.mono' (hmeas.pow 2) ?_
    filter_upwards [hpointwise] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have hmem : MemLp (gradSlice v ψ) 2 μT := by
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    simpa only [Real.norm_eq_abs, sq_abs] using hint_sq
  refine ⟨hmem, ?_⟩
  refine (integral_mono_ae hint_sq houter_int hpointwise).trans_eq ?_
  rw [integral_const_mul, ← MeasureTheory.integral_prod_symm _ hv_sq_int]
  dsimp only [μΩ, μT]
  rw [← parabolicCylinderMeasure_def,
    ← setIntegral_spaceTimeCylinder_eq_prod (f := fun p ↦ ‖cylGradX v p‖ ^ 2),
    Lp.integral_norm_sq_eq_norm_sq]

theorem integrable_tailInt_mul
    {a : ℝ → ℝ} (ha : Integrable a (volume.restrict (Ioo 0 T)))
    (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    Integrable (fun t ↦ a t * tailInt T g t) (volume.restrict (Ioo 0 T)) := by
  refine (ha.bdd_mul (c := Real.sqrt T * ‖g‖) (aestronglyMeasurable_tailInt g) ?_).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_tailInt_le g ht

/-- Extension of `HasZeroInitVelocity v 0` from smooth temporal test functions with $\eta(T) = 0$
to arbitrary temporal test functions $g \in L^2(0, T)$ paired with backward primitive
`tailInt T g`. -/
theorem test_l2_of_hasZeroInitVelocity_zero
    {v : H1Cylinder Omega T} (hv_vel : HasZeroInitVelocity v 0)
    (ψ : H10Spatial Omega) (g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    (∫ t in Ioo 0 T,
      cylTimeCoeff (cylDt v) (W1p.value (ψ : W1p volume Omega 2)) t * g t) +
      (∫ t in Ioo 0 T, gradSlice v ψ t * tailInt T g t) = 0 := by
  let ΩT : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  let μT := volume.restrict (Ioo 0 T)
  let d_fn := cylTimeCoeff (cylDt v) (W1p.value (ψ : W1p volume Omega 2))
  let g_fn := gradSlice v ψ
  have hd_mem := (memLp_cylTimeCoeff_and_sq_le (cylDt v) (W1p.value (ψ : W1p volume Omega 2))).1
  have hg_int : Integrable g_fn μT := integrableOn_gradSlice v ψ
  let d_L2 : Lp ℝ 2 μT := hd_mem.toLp d_fn
  let L₁ : Lp ℝ 2 μT →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun f ↦ ∫ t in Ioo 0 T, d_fn t * f t
          map_add' := fun f₁ f₂ ↦ by
            have heq : ∀ f : Lp ℝ 2 μT, ∫ t in Ioo 0 T, d_fn t * f t = ⟪d_L2, f⟫_ℝ := by
              intro f
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hd_mem.coeFn_toLp] with t ht
              rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
            rw [heq, heq, heq, inner_add_right]
          map_smul' := fun c f ↦ by
            have heq : ∀ f : Lp ℝ 2 μT, ∫ t in Ioo 0 T, d_fn t * f t = ⟪d_L2, f⟫_ℝ := by
              intro f
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hd_mem.coeFn_toLp] with t ht
              rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
            rw [heq, heq, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      cont := by
        have heq : (fun f : Lp ℝ 2 μT ↦ ∫ t in Ioo 0 T, d_fn t * f t) =
            fun f ↦ ⟪d_L2, f⟫_ℝ := by
          ext f
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hd_mem.coeFn_toLp] with t ht
          rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [heq]
        exact continuous_const.inner continuous_id }
  let L₂_lm : Lp ℝ 2 μT →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ t in Ioo 0 T, g_fn t * tailInt T f t
      map_add' := fun f₁ f₂ ↦ by
        have hae : (fun t ↦ g_fn t * tailInt T (f₁ + f₂) t) =ᵐ[μT]
            fun t ↦ g_fn t * tailInt T f₁ t + g_fn t * tailInt T f₂ t := by
          refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
          have hf := (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1.le) le_rfl))
            (Lp.coeFn_add f₁ f₂)
          have htail : tailInt T (f₁ + f₂) t = tailInt T f₁ t + tailInt T f₂ t := by
            rw [tailInt, tailInt, tailInt, ← integral_add
              (((Lp.memLp f₁).integrable one_le_two).mono_measure
                (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1.le) le_rfl))
              (((Lp.memLp f₂).integrable one_le_two).mono_measure
                (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1.le) le_rfl))]
            refine integral_congr_ae ?_
            filter_upwards [hf] with τ hτ
            rw [hτ, Pi.add_apply]
          dsimp only
          rw [htail, mul_add]
        rw [integral_congr_ae hae,
          integral_add (integrable_tailInt_mul hg_int f₁) (integrable_tailInt_mul hg_int f₂)]
      map_smul' := fun c f ↦ by
        have hae : (fun t ↦ g_fn t * tailInt T (c • f) t) =ᵐ[μT]
            fun t ↦ c * (g_fn t * tailInt T f t) := by
          refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
          have hf := (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1.le) le_rfl))
            (Lp.coeFn_smul c f)
          have htail : tailInt T (c • f) t = c * tailInt T f t := by
            rw [tailInt, tailInt, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [hf] with τ hτ
            rw [hτ, Pi.smul_apply, smul_eq_mul]
          dsimp only
          rw [htail]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  let L₂ : Lp ℝ 2 μT →L[ℝ] ℝ :=
    L₂_lm.mkContinuous (Real.sqrt T * ∫ t in Ioo 0 T, |g_fn t|) fun f ↦ by
      dsimp only [L₂_lm, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∫ t in Ioo 0 T, g_fn t * tailInt T f t|
          ≤ ∫ t in Ioo 0 T, |g_fn t * tailInt T f t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioo 0 T, |g_fn t| * (Real.sqrt T * ‖f‖) := by
            refine integral_mono_ae (integrable_tailInt_mul hg_int f).abs
              (hg_int.abs.mul_const _) ?_
            refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_tailInt_le f ht) (abs_nonneg _)
        _ = (Real.sqrt T * ∫ t in Ioo 0 T, |g_fn t|) * ‖f‖ := by
            rw [integral_mul_const]; ring
  have hclosed : IsClosed {f : Lp ℝ 2 μT | L₁ f + L₂ f = 0} :=
    isClosed_singleton.preimage (L₁.continuous.add L₂.continuous)
  have hrange : Set.range (testFunctionLpₗ (volume : Measure ℝ) ΩT 2) ⊆
      {f : Lp ℝ 2 μT | L₁ f + L₂ f = 0} := by
    rintro _ ⟨φ, rfl⟩
    simp only [testFunctionLpₗ_apply]
    let f₀ := testFunctionLp (mu := volume) (Omega := ΩT) 2 φ
    have hvel := hv_vel ψ (testBackPrim T φ) (contDiff_testBackPrim T φ) (testBackPrim_term T φ)
    rw [inner_zero_left, integral_cylDt_ofSpatialTemporal_eq,
      integral_cylGradX_ofSpatialTemporal_eq] at hvel
    have h1 : L₁ f₀ = ∫ t in Ioo 0 T, d_fn t * deriv (testBackPrim T φ) t := by
      change ∫ t in Ioo 0 T, d_fn t * f₀ t = _
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := ΩT) 2 φ] with t ht
      rw [ht, (hasDerivAt_testBackPrim T φ t).deriv]
    have h2 : L₂ f₀ = -∫ t in Ioo 0 T, g_fn t * testBackPrim T φ t := by
      change ∫ t in Ioo 0 T, g_fn t * tailInt T f₀ t = _
      rw [← integral_neg]
      refine integral_congr_ae ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
      dsimp only
      rw [testBackPrim_eq_neg_tailInt ht]
      ring
    dsimp only [d_fn, g_fn] at h1 h2
    change L₁ f₀ + L₂ f₀ = 0
    linarith [hvel, h1, h2]
  have hcl := hclosed.closure_subset_iff.2 hrange
  rw [(denseRange_testFunctionLpₗ_Ioo T).closure_eq] at hcl
  exact hcl (Set.mem_univ g)

/-! ### Fubini Symmetry Identity on Hilbert-Valued Integrals -/

/-- Fubini triangular symmetry identity for Hilbert-valued Bochner integrals:
$2 \int_0^s \int_t^s \langle u(t), u(\tau) \rangle\,d\tau\,dt = \|\int_0^s u(t)\,dt\|^2$. -/
theorem two_mul_integral_lt_inner_eq_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℝ} (_hs : 0 < s) {u : ℝ → E} (hu : Integrable u (volume.restrict (Ioo 0 s))) :
    2 * ∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪u t, u τ⟫_ℝ = ‖∫ t in Ioo 0 s, u t‖ ^ 2 := by
  let μs := volume.restrict (Ioo 0 s)
  let φ : ℝ × ℝ → ℝ := fun q ↦ ⟪u q.1, u q.2⟫_ℝ
  have hφ_int : Integrable φ (μs.prod μs) := by
    have hmeas : AEStronglyMeasurable φ (μs.prod μs) :=
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).inner
        (hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hbd : Integrable (fun q : ℝ × ℝ ↦ ‖u q.1‖ * ‖u q.2‖) (μs.prod μs) :=
      hu.norm.mul_prod hu.norm
    exact hbd.mono' hmeas (Eventually.of_forall fun q ↦ by
      dsimp only [φ]; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have htot : ∫ q, φ q ∂(μs.prod μs) = ‖∫ t in Ioo 0 s, u t‖ ^ 2 := by
    rw [MeasureTheory.integral_prod _ hφ_int, ← real_inner_self_eq_norm_sq]
    have hstep : ∀ t : ℝ, ∫ τ, ⟪u t, u τ⟫_ℝ ∂μs = ⟪∫ τ in Ioo 0 s, u τ, u t⟫_ℝ := fun t ↦ by
      rw [real_inner_comm]
      exact (innerSL ℝ (u t)).integral_comp_comm hu
    dsimp only [φ]
    simp_rw [hstep]
    exact (innerSL ℝ (∫ τ in Ioo 0 s, u τ)).integral_comp_comm hu
  let S₁ : Set (ℝ × ℝ) := {q | q.1 < q.2}
  let S₂ : Set (ℝ × ℝ) := {q | q.2 < q.1}
  let D : Set (ℝ × ℝ) := {q | q.1 = q.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hD_null : (μs.prod μs) D = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have h0 : (fun x ↦ μs (Prod.mk x ⁻¹' D)) = fun _ ↦ (0 : ℝ≥0∞) := funext fun x ↦ by
      have hpre : Prod.mk x ⁻¹' D = {x} := by ext y; simp [D, eq_comm]
      rw [hpre]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) zero_le
    rw [h0, lintegral_zero]
  have hsplit : φ =ᵐ[μs.prod μs] fun q ↦ S₁.indicator φ q + S₂.indicator φ q := by
    have hnotD : ∀ᵐ q ∂(μs.prod μs), q ∉ D := compl_mem_ae_iff.2 hD_null
    filter_upwards [hnotD] with q hq
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · simp [S₁, S₂, h, h.not_gt]
    · exact absurd h hq
    · simp [S₁, S₂, h, h.not_gt]
  have hswap : ∫ q, S₂.indicator φ q ∂(μs.prod μs) = ∫ q, S₁.indicator φ q ∂(μs.prod μs) := by
    have heq : (fun q : ℝ × ℝ ↦ S₂.indicator φ q) =
        (fun q : ℝ × ℝ ↦ S₁.indicator φ (Prod.swap q)) := by
      ext ⟨x, y⟩
      simp only [S₁, S₂, Set.indicator_apply, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
        φ, real_inner_comm]
    rw [heq]
    exact (Measure.measurePreserving_swap (μ := μs) (ν := μs)).integral_comp
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding (S₁.indicator φ)
  have hhalf : ∫ q, S₁.indicator φ q ∂(μs.prod μs) =
      ∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪u t, u τ⟫_ℝ := by
    rw [MeasureTheory.integral_prod _ (hφ_int.indicator hS₁)]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))
    dsimp only
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Ioo t s
    · have hτs : τ ∈ Ioo 0 s := ⟨ht.1.trans hτ.1, hτ.2⟩
      simp [S₁, hτ, hτs, hτ.1, φ]
    · by_cases hτs : τ ∈ Ioo 0 s
      · have hnt : ¬ t < τ := fun hlt ↦ hτ ⟨hlt, hτs.2⟩
        simp [S₁, hτ, hτs, hnt]
      · simp [hτ, hτs]
  rw [← htot, integral_congr_ae hsplit,
    integral_add (hφ_int.indicator hS₁) (hφ_int.indicator hS₂), hswap, hhalf]
  ring

/-- Scalar triangular identity:
$2 \int_0^s f(t) (\int_0^t f(\tau)\,d\tau)\,dt = (\int_0^s f(t)\,dt)^2$. -/
theorem two_mul_integral_mul_intervalIntegral_eq_sq
    {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioo 0 s))) :
    2 * ∫ t in Ioo 0 s, f t * ∫ τ in (0 : ℝ)..t, f τ = (∫ t in Ioo 0 s, f t) ^ 2 := by
  let μs := volume.restrict (Ioo 0 s)
  let φ : ℝ × ℝ → ℝ := fun q ↦ f q.1 * f q.2
  have hφ_int : Integrable φ (μs.prod μs) := hf.mul_prod hf
  let S₁ : Set (ℝ × ℝ) := {q | q.1 < q.2}
  let S₂ : Set (ℝ × ℝ) := {q | q.2 < q.1}
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have h1 : ∫ t in Ioo 0 s, f t * ∫ τ in (0 : ℝ)..t, f τ =
      ∫ q, S₂.indicator φ q ∂(μs.prod μs) := by
    rw [MeasureTheory.integral_prod _ (hφ_int.indicator hS₂)]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))
    dsimp only
    have hτ : ∫ τ in (0 : ℝ)..t, f τ = ∫ τ in Ioo 0 t, f τ := by
      rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hτ, ← MeasureTheory.integral_const_mul]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    by_cases hτ' : τ ∈ Ioo 0 t
    · have hτs : τ ∈ Ioo 0 s := ⟨hτ'.1, hτ'.2.trans ht.2⟩
      simp [S₂, hτ', hτs, hτ'.2, φ]
    · by_cases hτs : τ ∈ Ioo 0 s
      · have hnt : ¬ τ < t := fun hlt ↦ hτ' ⟨hτs.1, hlt⟩
        simp [S₂, hτ', hτs, hnt]
      · simp [hτ', hτs]
  have hswap : ∫ q, S₂.indicator φ q ∂(μs.prod μs) =
      ∫ t in Ioo 0 s, ∫ τ in Ioo t s, ⟪f t, f τ⟫_ℝ := by
    have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_fst measurable_snd
    have heq : (fun q : ℝ × ℝ ↦ S₂.indicator φ q) =
        (fun q : ℝ × ℝ ↦ S₁.indicator (fun p ↦ ⟪f p.1, f p.2⟫_ℝ) (Prod.swap q)) := by
      ext ⟨x, y⟩
      simp only [S₁, S₂, Set.indicator_apply, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
        φ, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [heq,
      (Measure.measurePreserving_swap (μ := μs) (ν := μs)).integral_comp
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
        (S₁.indicator (fun p ↦ ⟪f p.1, f p.2⟫_ℝ)),
      MeasureTheory.integral_prod _ ((hf.mul_prod hf).congr
        (Eventually.of_forall fun q ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm])
        |>.indicator hS₁)]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))
    dsimp only
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    by_cases hτ : τ ∈ Ioo t s
    · have hτs : τ ∈ Ioo 0 s := ⟨ht.1.trans hτ.1, hτ.2⟩
      simp [S₁, hτ, hτs, hτ.1]
    · by_cases hτs : τ ∈ Ioo 0 s
      · have hnt : ¬ t < τ := fun hlt ↦ hτ ⟨hlt, hτs.2⟩
        simp [S₁, hτ, hτs, hnt]
      · simp [hτ, hτs]
  rw [h1, hswap]
  have h2 := two_mul_integral_lt_inner_eq_norm_sq hs hf
  simpa only [Real.norm_eq_abs, sq_abs] using h2

end InitVelocity

end Papers.arxiv_2512_23807

end
