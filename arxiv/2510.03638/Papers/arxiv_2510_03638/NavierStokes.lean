module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03638.PeriodicSolenoidal
public import Papers.arxiv_2510_03638.Sufficiency
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import PaperLib.Analysis.PDE.SteadyNavierStokes.AbstractOseen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Steady 2D Periodic Navier–Stokes Well-Posedness and Cell-Average Implicit Realizability

Formalizes Section 3.2 (Theorem 3.6 `thm:ns-existence`, Corollary 3.7 `coro:ns-discrete`) and
Appendix D (`sec:app-ns`) of Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin,
*"Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling"*
(`arXiv:2510.03638v4`) under standard Lean axioms on `[0, 2π]²`:

* `nsTrilinear`, `nsTrilinearCLM`, `abs_nsTrilinear_le`, `nsTrilinear_self_eq_zero`: convective
  trilinear form `b(u, v, w)`, `L⁴ × L² × L⁴` continuity, and skew-symmetry `b(u, v, v) = 0`.
* `IsPeriodicWeakSteadyNSSolution`, `nsSmallDataConst`, `nsForcingBall`, `nsSteadySolution`,
  `exists_smallData_steadyNS_and_dense_locallyLipschitz`: small-data existence, uniqueness, and
  dense local Lipschitzness of `f ↦ u_*(f)`.
* `CellPartition2D`, `cellRestrictionScalarCLM`, `cellLiftingScalarCLM`, `cellLiftingVecCLM`,
  `nsDiscreteDomain`, `nsDiscreteMap`,
  `locallyLipschitzOn_and_exists_regularImplicitOp_nsDiscreteMap`, `coro_ns_discrete`: cell-average
  restriction/lifting and regular implicit operator realizability.
* `uniformTorusGrid`, `exists_nontrivial_solenoidal_in_nsDiscreteDomain`: concrete `M × M` grid
  partition and non-degenerate solenoidal discrete forcing witness.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2510_03638

local instance instFactNsPeriodPosNavierStokes : Fact (0 < nsPeriod) := ⟨nsPeriod_pos⟩

local instance instHolderTripleTwoTwoOne : ENNReal.HolderTriple 2 2 1 :=
  ⟨ENNReal.inv_two_add_inv_two.trans inv_one.symm⟩

local instance instHolderTripleFourFourTwo : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)
  rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩

/-! ### 1. Periodic `L⁴` Sobolev Bound and Convective Trilinear Form on `𝕍` -/

/-- Uniform `H¹([0, 2π]²) ↪ L⁶([0, 2π]²) ↪ L⁴([0, 2π]²)` bound on velocity components in
`NsSpaceV`. -/
theorem exists_memLp_four_nsSpaceV :
    ∃ C₄ > 0, ∀ (u : NsSpaceV) (i : Fin 2),
      MemLp ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure ∧
      (eLpNorm ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure).toReal ≤ C₄ * ‖u‖ := by
  obtain ⟨C₆, hC₆_pos, hC₆⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one
      (by decide : 2 ≤ 3) nsPeriod
  let α : ℝ := (nsPeriod ^ 2) ^ (1 / (4 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (sq_pos_of_pos nsPeriod_pos) _
  refine ⟨C₆ * Real.sqrt 2 * α, by positivity, fun u i ↦ ?_⟩
  obtain ⟨hmem6, hbd6⟩ := hC₆ (u.comp i)
  refine ⟨hmem6.mono_exponent (by norm_num), ?_⟩
  have h46 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := 6) (by norm_num)
    hmem6.aestronglyMeasurable
  have huniv : nsBoxMeasure Set.univ ^ (1 / (4 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) =
      ENNReal.ofReal α := by
    rw [nsBoxMeasure_univ, ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos nsPeriod_pos)]
  have hle_enn : eLpNorm ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure ≤
      ENNReal.ofReal ((C₆ * Real.sqrt 2 * α) * ‖u‖) := by
    calc
      eLpNorm ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure
          ≤ eLpNorm ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 6 nsBoxMeasure *
              ENNReal.ofReal α := by rwa [huniv] at h46
      _ ≤ ENNReal.ofReal (C₆ * ‖u.comp i‖) * ENNReal.ofReal α := by gcongr
      _ = ENNReal.ofReal (C₆ * ‖u.comp i‖ * α) :=
        (ENNReal.ofReal_mul (mul_nonneg hC₆_pos.le (norm_nonneg _))).symm
      _ ≤ ENNReal.ofReal ((C₆ * Real.sqrt 2 * α) * ‖u‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left (norm_comp_le_sqrt_two_mul_norm u i) hC₆_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hα_pos.le
        linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Positive `L⁴` Sobolev constant on `NsSpaceV`. -/
def nsL4Const : ℝ := Classical.choose exists_memLp_four_nsSpaceV

theorem nsL4Const_pos : 0 < nsL4Const :=
  (Classical.choose_spec exists_memLp_four_nsSpaceV).1

theorem memLp_four_nsSpaceV_comp (u : NsSpaceV) (i : Fin 2) :
    MemLp ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure :=
  ((Classical.choose_spec exists_memLp_four_nsSpaceV).2 u i).1

theorem eLpNorm_four_toReal_nsSpaceV_comp_le (u : NsSpaceV) (i : Fin 2) :
    (eLpNorm ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure).toReal ≤
      nsL4Const * ‖u‖ :=
  ((Classical.choose_spec exists_memLp_four_nsSpaceV).2 u i).2

/-- Pointwise velocity products `u_i w_j` belong to `L²([0, 2π]²)` with `L²` norm bounded by
`nsL4Const ^ 2 * ‖u‖ * ‖w‖`. -/
theorem memLp_two_mul_nsSpaceV_comp (u w : NsSpaceV) (i j : Fin 2) :
    MemLp (fun x ↦ (u.comp i).val x * (w.comp j).val x) 2 nsBoxMeasure ∧
    (eLpNorm (fun x ↦ (u.comp i).val x * (w.comp j).val x) 2 nsBoxMeasure).toReal ≤
      nsL4Const ^ 2 * ‖u‖ * ‖w‖ := by
  have hu := memLp_four_nsSpaceV_comp u i
  have hw := memLp_four_nsSpaceV_comp w j
  refine ⟨hu.fun_mul hw, ?_⟩
  have hsmul := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    hu.aestronglyMeasurable hw.aestronglyMeasurable
  have hfin := ENNReal.mul_ne_top hu.eLpNorm_ne_top hw.eLpNorm_ne_top
  calc
    (eLpNorm (fun x ↦ (u.comp i).val x * (w.comp j).val x) 2 nsBoxMeasure).toReal
        ≤ (eLpNorm ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure *
            eLpNorm ((w.comp j).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure).toReal :=
      ENNReal.toReal_mono hfin hsmul
    _ = (eLpNorm ((u.comp i).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure).toReal *
          (eLpNorm ((w.comp j).val : UnitAddTorus (Fin 2) → ℝ) 4 nsBoxMeasure).toReal :=
      ENNReal.toReal_mul
    _ ≤ (nsL4Const * ‖u‖) * (nsL4Const * ‖w‖) :=
      mul_le_mul (eLpNorm_four_toReal_nsSpaceV_comp_le u i)
        (eLpNorm_four_toReal_nsSpaceV_comp_le w j) ENNReal.toReal_nonneg
        (mul_nonneg nsL4Const_pos.le (norm_nonneg u))
    _ = nsL4Const ^ 2 * ‖u‖ * ‖w‖ := by ring

/-- Integrability and `L⁴ × L² × L⁴` Cauchy–Schwarz bound for each scalar convective integrand
`u_i (∂_i v_j) w_j`. -/
theorem integrable_and_abs_integral_convectiveTerm (u v w : NsSpaceV) (i j : Fin 2) :
    Integrable
      (fun x ↦ (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x * (w.comp j).val x)
      nsBoxMeasure ∧
    |∫ x, (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x * (w.comp j).val x
        ∂nsBoxMeasure| ≤ nsL4Const ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨hmem_uw, hnorm_uw⟩ := memLp_two_mul_nsSpaceV_comp u w i j
  let UW : Lp ℝ 2 nsBoxMeasure := hmem_uw.toLp (fun x ↦ (u.comp i).val x * (w.comp j).val x)
  let G : Lp ℝ 2 nsBoxMeasure := PeriodicSobolev.toL2 (periodicPartialDeriv 0 i (v.comp j))
  have hint_prod : Integrable (fun x ↦ ((u.comp i).val x * (w.comp j).val x) * G x)
      nsBoxMeasure := hmem_uw.integrable_mul (Lp.memLp G)
  have hint : Integrable
      (fun x ↦ (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x * (w.comp j).val x)
      nsBoxMeasure :=
    hint_prod.congr (Eventually.of_forall fun x ↦ by
      simp only [G, PeriodicSobolev.toL2_apply]; ring)
  have heq_inner :
      ∫ x, (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x * (w.comp j).val x
        ∂nsBoxMeasure = ⟪G, UW⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hmem_uw.coeFn_toLp.mono fun x hx ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, UW, G, PeriodicSobolev.toL2_apply] at hx ⊢
    rw [hx]; ring
  have hnorm_UW : ‖UW‖ ≤ nsL4Const ^ 2 * ‖u‖ * ‖w‖ := by
    simpa only [UW, Lp.norm_toLp] using hnorm_uw
  refine ⟨hint, heq_inner ▸ ?_⟩
  calc
    |⟪G, UW⟫_ℝ| ≤ ‖G‖ * ‖UW‖ := abs_real_inner_le_norm G UW
    _ ≤ ‖v‖ * (nsL4Const ^ 2 * ‖u‖ * ‖w‖) :=
      mul_le_mul (norm_toL2_periodicPartialDeriv_le v i j) hnorm_UW (norm_nonneg UW) (norm_nonneg v)
    _ = nsL4Const ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-- Convective trilinear form `b(u, v, w) = ∑_{i, j} ∫_Ω u_i (∂_i v_j) w_j` on `NsSpaceV`. -/
def nsTrilinear (u v w : NsSpaceV) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    ∫ x, (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x * (w.comp j).val x
      ∂nsBoxMeasure

theorem nsTrilinear_def (u v w : NsSpaceV) :
    nsTrilinear u v w = ∑ i : Fin 2, ∑ j : Fin 2,
      ∫ x, (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x * (w.comp j).val x
        ∂nsBoxMeasure := rfl

/-- Positive trilinear continuity constant `M = 4 * nsL4Const ^ 2` on `NsSpaceV`. -/
def nsConvectiveConst : ℝ := 4 * nsL4Const ^ 2

theorem nsConvectiveConst_pos : 0 < nsConvectiveConst := by
  unfold nsConvectiveConst; have := nsL4Const_pos; positivity

/-- Trilinear continuity bound `|b(u, v, w)| ≤ M ‖u‖_𝕍 ‖v‖_𝕍 ‖w‖_𝕍` on `NsSpaceV`. -/
theorem abs_nsTrilinear_le (u v w : NsSpaceV) :
    |nsTrilinear u v w| ≤ nsConvectiveConst * ‖u‖ * ‖v‖ * ‖w‖ := by
  rw [nsTrilinear_def]
  calc
    |∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x, (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x * (w.comp j).val x
          ∂nsBoxMeasure|
        ≤ ∑ i : Fin 2, ∑ j : Fin 2,
            |∫ x, (u.comp i).val x * (periodicPartialDeriv 0 i (v.comp j)).val x *
              (w.comp j).val x ∂nsBoxMeasure| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (nsL4Const ^ 2 * ‖u‖ * ‖v‖ * ‖w‖) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (integrable_and_abs_integral_convectiveTerm u v w i j).2
    _ = nsConvectiveConst * ‖u‖ * ‖v‖ * ‖w‖ := by
      simp only [Fin.sum_univ_two, nsConvectiveConst]; ring

theorem nsTrilinear_add_left (u₁ u₂ v w : NsSpaceV) :
    nsTrilinear (u₁ + u₂) v w = nsTrilinear u₁ v w + nsTrilinear u₂ v w := by
  simp only [nsTrilinear_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_add (integrable_and_abs_integral_convectiveTerm u₁ v w i j).1
    (integrable_and_abs_integral_convectiveTerm u₂ v w i j).1]
  refine integral_congr_ae ((Lp.coeFn_add (u₁.comp i).val (u₂.comp i).val).mono fun x hx ↦ ?_)
  change (((u₁.comp i + u₂.comp i).val) x) * _ * _ = _ + _
  rw [PeriodicSobolev.val_add, hx, Pi.add_apply]; ring

theorem nsTrilinear_smul_left (c : ℝ) (u v w : NsSpaceV) :
    nsTrilinear (c • u) v w = c * nsTrilinear u v w := by
  simp only [nsTrilinear_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c (u.comp i).val).mono fun x hx ↦ ?_)
  change (((c • u.comp i).val) x) * _ * _ = c * _
  rw [PeriodicSobolev.val_smul, hx, Pi.smul_apply, smul_eq_mul]; ring

theorem nsTrilinear_add_mid (u v₁ v₂ w : NsSpaceV) :
    nsTrilinear u (v₁ + v₂) w = nsTrilinear u v₁ w + nsTrilinear u v₂ w := by
  simp only [nsTrilinear_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hlin : periodicPartialDeriv 0 i ((v₁ + v₂).comp j) =
      periodicPartialDeriv 0 i (v₁.comp j) + periodicPartialDeriv 0 i (v₂.comp j) := by
    rw [NsSpaceV.comp_add, Pi.add_apply, map_add]
  have hae := Lp.coeFn_add (periodicPartialDeriv 0 i (v₁.comp j)).val
    (periodicPartialDeriv 0 i (v₂.comp j)).val
  rw [← integral_add (integrable_and_abs_integral_convectiveTerm u v₁ w i j).1
    (integrable_and_abs_integral_convectiveTerm u v₂ w i j).1]
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  change _ * (((periodicPartialDeriv 0 i ((v₁ + v₂).comp j)).val) x) * _ = _ + _
  rw [hlin, PeriodicSobolev.val_add, hx, Pi.add_apply]; ring

theorem nsTrilinear_smul_mid (c : ℝ) (u v w : NsSpaceV) :
    nsTrilinear u (c • v) w = c * nsTrilinear u v w := by
  simp only [nsTrilinear_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hlin : periodicPartialDeriv 0 i ((c • v).comp j) =
      c • periodicPartialDeriv 0 i (v.comp j) := by
    rw [NsSpaceV.comp_smul, Pi.smul_apply, map_smul]
  rw [← integral_const_mul]
  refine integral_congr_ae
    ((Lp.coeFn_smul c (periodicPartialDeriv 0 i (v.comp j)).val).mono fun x hx ↦ ?_)
  change _ * (((periodicPartialDeriv 0 i ((c • v).comp j)).val) x) * _ = c * _
  rw [hlin, PeriodicSobolev.val_smul, hx, Pi.smul_apply, smul_eq_mul]; ring

theorem nsTrilinear_add_right (u v w₁ w₂ : NsSpaceV) :
    nsTrilinear u v (w₁ + w₂) = nsTrilinear u v w₁ + nsTrilinear u v w₂ := by
  simp only [nsTrilinear_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_add (integrable_and_abs_integral_convectiveTerm u v w₁ i j).1
    (integrable_and_abs_integral_convectiveTerm u v w₂ i j).1]
  refine integral_congr_ae ((Lp.coeFn_add (w₁.comp j).val (w₂.comp j).val).mono fun x hx ↦ ?_)
  change _ * _ * (((w₁.comp j + w₂.comp j).val) x) = _ + _
  rw [PeriodicSobolev.val_add, hx, Pi.add_apply]; ring

theorem nsTrilinear_smul_right (c : ℝ) (u v w : NsSpaceV) :
    nsTrilinear u v (c • w) = c * nsTrilinear u v w := by
  simp only [nsTrilinear_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c (w.comp j).val).mono fun x hx ↦ ?_)
  change _ * _ * (((c • w.comp j).val) x) = c * _
  rw [PeriodicSobolev.val_smul, hx, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuous trilinear convective operator `NsSpaceV →L[ℝ] NsSpaceV →L[ℝ] NsSpaceV →L[ℝ] ℝ`. -/
def nsTrilinearCLM : NsSpaceV →L[ℝ] NsSpaceV →L[ℝ] NsSpaceV →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            LinearMap.mkContinuous
              { toFun := fun w ↦ nsTrilinear u v w
                map_add' := nsTrilinear_add_right u v
                map_smul' := fun c w ↦ nsTrilinear_smul_right c u v w }
              (nsConvectiveConst * ‖u‖ * ‖v‖) fun w ↦ by
                rw [Real.norm_eq_abs]; exact abs_nsTrilinear_le u v w
          map_add' := fun v₁ v₂ ↦ by ext w; exact nsTrilinear_add_mid u v₁ v₂ w
          map_smul' := fun c v ↦ by ext w; exact nsTrilinear_smul_mid c u v w }
      map_add' := fun u₁ u₂ ↦ by ext v w; exact nsTrilinear_add_left u₁ u₂ v w
      map_smul' := fun c u ↦ by ext v w; exact nsTrilinear_smul_left c u v w }
    nsConvectiveConst fun u v ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg nsConvectiveConst_pos.le (norm_nonneg u)) (norm_nonneg v))
        fun w ↦ abs_nsTrilinear_le u v w

@[simp]
theorem nsTrilinearCLM_apply (u v w : NsSpaceV) :
    nsTrilinearCLM u v w = nsTrilinear u v w := rfl

private theorem mem_symmFinset_iff (S : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private theorem ae_eq_complexTrigSum {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ k, -k ∈ T ↔ k ∈ T) {φ : Lp ℝ 2 nsBoxMeasure}
    (hsupp : ∀ k, k ∉ T → torusCosCoeff (φ : UnitAddTorus (Fin 2) → ℝ) k = 0 ∧
      torusSinCoeff (φ : UnitAddTorus (Fin 2) → ℝ) k = 0) :
    let α : (Fin 2 → ℤ) → ℂ := fun k ↦
      ((torusCosCoeff (φ : UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) +
        ((torusSinCoeff (φ : UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) * I
    let C : UnitAddTorus (Fin 2) → ℂ := fun z ↦ ∑ k ∈ T, α k * mFourier k z
    (∀ z, ((C z).re : ℂ) = C z) ∧
    ((φ : UnitAddTorus (Fin 2) → ℝ) =ᵐ[nsBoxMeasure] fun z ↦ (C z).re) := by
  intro α C
  have hconj_α (k : Fin 2 → ℤ) : conj (α k) = α (-k) := by
    simp [α, torusCosCoeff_neg, torusSinCoeff_neg]
  have hreal (z : UnitAddTorus (Fin 2)) : ((C z).re : ℂ) = C z := by
    have hconj : conj (C z) = C z := by
      simp only [C, map_sum, map_mul, hconj_α, ← mFourier_neg]
      exact Finset.sum_nbij (- ·) (fun _ hk ↦ (hT _).2 hk)
        (fun _ _ _ _ h ↦ neg_inj.1 h) (fun k hk ↦ ⟨-k, (hT k).2 hk, neg_neg k⟩) fun _ _ ↦ rfl
    have him : (C z).im = 0 := by
      have := congrArg Complex.im hconj; simp only [conj_im] at this; linarith
    exact Complex.ext rfl him.symm
  let R : UnitAddTorus (Fin 2) → ℝ := fun z ↦ (C z).re
  have hR_cont : Continuous R := by dsimp [R, C]; fun_prop
  have hmem : MemLp R 2 nsBoxMeasure := hR_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hcoeff (n : Fin 2 → ℤ) :
      ((torusCosCoeff R n : ℝ) : ℂ) + ((torusSinCoeff R n : ℝ) : ℂ) * I = α n := by
    have hint : Integrable (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-n) z * ((R z : ℝ) : ℂ)) :=
      ((mFourier (-n)).continuous.mul
        (Complex.continuous_ofReal.comp hR_cont)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hcos_re : torusCosCoeff R n =
        (∫ z : UnitAddTorus (Fin 2), mFourier (-n) z * ((R z : ℝ) : ℂ)).re := by
      rw [torusCosCoeff_def, show (∫ z, mFourier (-n) z * ((R z : ℝ) : ℂ)).re =
          Complex.reCLM (∫ z, mFourier (-n) z * ((R z : ℝ) : ℂ)) from rfl,
        ← Complex.reCLM.integral_comp_comm hint]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_re])
    have hsin_im : torusSinCoeff R n =
        (∫ z : UnitAddTorus (Fin 2), mFourier (-n) z * ((R z : ℝ) : ℂ)).im := by
      rw [torusSinCoeff_def, show (∫ z, mFourier (-n) z * ((R z : ℝ) : ℂ)).im =
          Complex.imCLM (∫ z, mFourier (-n) z * ((R z : ℝ) : ℂ)) from rfl,
        ← Complex.imCLM.integral_comp_comm hint]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_im])
    rw [hcos_re, hsin_im, Complex.re_add_im]
    have hfn : (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-n) z * ((R z : ℝ) : ℂ)) =
        fun z ↦ ∑ k ∈ T, α k * mFourier (-n + k) z := by
      funext z; rw [show ((R z : ℝ) : ℂ) = C z from hreal z]; simp only [C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mFourier_add]; ring
    rw [hfn, integral_finsetSum T fun k _ ↦ Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _)]
    have hterm (k : Fin 2 → ℤ) :
        ∫ z : UnitAddTorus (Fin 2), α k * mFourier (-n + k) z = if k = n then α k else 0 := by
      rw [integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier]
      have heq : (-n + k = 0) ↔ k = n :=
        ⟨fun h ↦ eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h),
          fun h ↦ by simp [h]⟩
      rw [if_congr heq rfl rfl]; split_ifs <;> simp
    simp_rw [hterm]
    by_cases hn : n ∈ T
    · simp [hn]
    · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ n from fun hkn ↦ hn (hkn ▸ hk)]]
      obtain ⟨hc0, hs0⟩ := hsupp n hn; simp [α, hc0, hs0]
  have hlp_eq : φ = hmem.toLp R := by
    refine eq_of_torusCoeff_eq_periodic nsPeriod_pos (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff nsPeriod_pos).1 hmem.coeFn_toLp)]
      simpa [α] using (congrArg Complex.re (hcoeff n)).symm
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff nsPeriod_pos).1 hmem.coeFn_toLp)]
      simpa [α] using (congrArg Complex.im (hcoeff n)).symm
  refine ⟨hreal, ?_⟩
  conv_lhs => rw [hlp_eq]
  exact hmem.coeFn_toLp

private theorem nsTrilinear_nsFreqTrunc_self_eq_zero (S : Finset (Fin 2 → ℤ)) (u v : NsSpaceV) :
    nsTrilinear (nsFreqTrunc S u) (nsFreqTrunc S v) (nsFreqTrunc S v) = 0 := by
  set uS := nsFreqTrunc S u
  set vS := nsFreqTrunc S v
  let T : Finset (Fin 2 → ℤ) := S ∪ S.image Neg.neg
  have hT : ∀ k, -k ∈ T ↔ k ∈ T := mem_symmFinset_iff S
  let αu : Fin 2 → (Fin 2 → ℤ) → ℂ := fun i k ↦
    ((torusCosCoeff ((uS.comp i).val : UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) +
      ((torusSinCoeff ((uS.comp i).val : UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) * I
  let αv : Fin 2 → (Fin 2 → ℤ) → ℂ := fun j k ↦
    ((torusCosCoeff ((vS.comp j).val : UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) +
      ((torusSinCoeff ((vS.comp j).val : UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) * I
  let αdv : Fin 2 → Fin 2 → (Fin 2 → ℤ) → ℂ := fun i j k ↦
    ((torusCosCoeff ((periodicPartialDeriv 0 i (vS.comp j)).val :
        UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) +
      ((torusSinCoeff ((periodicPartialDeriv 0 i (vS.comp j)).val :
        UnitAddTorus (Fin 2) → ℝ) k : ℝ) : ℂ) * I
  have hαdv (i j : Fin 2) (m : Fin 2 → ℤ) : αdv i j m = I * (m i : ℂ) * αv j m := by
    simp only [αdv, αv, torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv,
      ofReal_mul, ofReal_neg, ofReal_intCast]
    apply Complex.ext <;> simp
  have hdiv_uS (k : Fin 2 → ℤ) : ∑ i : Fin 2, (k i : ℂ) * αu i k = 0 := by
    obtain ⟨hc, hs⟩ :=
      (periodicPartialDeriv_div_eq_zero_iff (uS.comp 0) (uS.comp 1)).mp uS.divFree k
    rw [Fin.sum_univ_two]
    apply Complex.ext
    · simp only [αu, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, ofReal_re,
        ofReal_im, I_re, I_im, mul_zero, add_zero, zero_re]; exact hc
    · simp only [αu, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_add,
        ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_im]; exact hs
  have hu_ae (i : Fin 2) := ae_eq_complexTrigSum hT (φ := (uS.comp i).val) fun k hk ↦ by
    simp [uS, T, PeriodicSobolev.torusCosCoeff_freqTrunc,
      PeriodicSobolev.torusSinCoeff_freqTrunc, hk]
  have hv_ae (j : Fin 2) := ae_eq_complexTrigSum hT (φ := (vS.comp j).val) fun k hk ↦ by
    simp [vS, T, PeriodicSobolev.torusCosCoeff_freqTrunc,
      PeriodicSobolev.torusSinCoeff_freqTrunc, hk]
  have hdv_ae (i j : Fin 2) := ae_eq_complexTrigSum hT
      (φ := (periodicPartialDeriv 0 i (vS.comp j)).val) fun k hk ↦ by
    simp [vS, T, torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv,
      PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc, hk]
  let Cu : Fin 2 → UnitAddTorus (Fin 2) → ℂ := fun i z ↦ ∑ k ∈ T, αu i k * mFourier k z
  let Cv : Fin 2 → UnitAddTorus (Fin 2) → ℂ := fun j z ↦ ∑ m ∈ T, αv j m * mFourier m z
  let Cdv : Fin 2 → Fin 2 → UnitAddTorus (Fin 2) → ℂ := fun i j z ↦
    ∑ m ∈ T, αdv i j m * mFourier m z
  have hterm_re (i j : Fin 2) :
      ∫ z, (uS.comp i).val z * (periodicPartialDeriv 0 i (vS.comp j)).val z * (vS.comp j).val z
          ∂nsBoxMeasure =
        nsPeriod ^ 2 * (∫ z : UnitAddTorus (Fin 2), Cu i z * Cdv i j z * Cv j z).re := by
    have hae : (fun z ↦ (uS.comp i).val z * (periodicPartialDeriv 0 i (vS.comp j)).val z *
          (vS.comp j).val z) =ᵐ[nsBoxMeasure]
        fun z ↦ (Cu i z).re * (Cdv i j z).re * (Cv j z).re := by
      filter_upwards [(hu_ae i).2, (hdv_ae i j).2, (hv_ae j).2] with z h1 h2 h3
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h3
    rw [integral_congr_ae hae, integral_periodicBoxMeasure_real nsPeriod_pos.le]
    congr 1
    have hprod_re (z : UnitAddTorus (Fin 2)) :
        (Cu i z).re * (Cdv i j z).re * (Cv j z).re =
          Complex.reCLM (Cu i z * Cdv i j z * Cv j z) := by
      have h1 : (((Cu i z).re * (Cdv i j z).re * (Cv j z).re : ℝ) : ℂ) =
          Cu i z * Cdv i j z * Cv j z := by
        push_cast; rw [(hu_ae i).1 z, (hdv_ae i j).1 z, (hv_ae j).1 z]
      exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h1)
    simp_rw [hprod_re]
    have hint_c : Integrable (fun z : UnitAddTorus (Fin 2) ↦ Cu i z * Cdv i j z * Cv j z) :=
      (show Continuous fun z ↦ Cu i z * Cdv i j z * Cv j z by
        dsimp [Cu, Cv, Cdv]; fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
    exact Complex.reCLM.integral_comp_comm hint_c
  rw [nsTrilinear_def]
  simp_rw [hterm_re, ← Finset.mul_sum]
  suffices hzero : ∑ i : Fin 2, ∑ j : Fin 2,
      (∫ z : UnitAddTorus (Fin 2), Cu i z * Cdv i j z * Cv j z) = 0 by
    have hre : ∑ i : Fin 2, ∑ j : Fin 2,
        (∫ z : UnitAddTorus (Fin 2), Cu i z * Cdv i j z * Cv j z).re = 0 := by
      simp only [Fin.sum_univ_two] at hzero ⊢
      simpa using congrArg Complex.re hzero
    rw [hre, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hexpand (i : Fin 2) :
      ∫ z : UnitAddTorus (Fin 2), Cu i z * Cdv i j z * Cv j z =
        ∑ k ∈ T, ∑ m ∈ T, ∑ n ∈ T,
          ((m i : ℂ) * αu i k) * I * αv j m * αv j n *
            (if k + m + n = 0 then (1 : ℂ) else 0) := by
    have hfn : (fun z : UnitAddTorus (Fin 2) ↦ Cu i z * Cdv i j z * Cv j z) =
        fun z ↦ ∑ k ∈ T, ∑ m ∈ T, ∑ n ∈ T,
          (((m i : ℂ) * αu i k) * I * αv j m * αv j n) * mFourier (k + m + n) z := by
      funext z
      calc
        Cu i z * Cdv i j z * Cv j z
            = ∑ k ∈ T, (αu i k * mFourier k z * ∑ m ∈ T, αdv i j m * mFourier m z) *
                (∑ n ∈ T, αv j n * mFourier n z) := by
          dsimp only [Cu, Cdv, Cv]; rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ k ∈ T, ∑ m ∈ T, ∑ n ∈ T,
              (((m i : ℂ) * αu i k) * I * αv j m * αv j n) * mFourier (k + m + n) z := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum (s := T) (a := αu i k * mFourier k z), Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [hαdv, mFourier_add, mFourier_add]; ring
    rw [hfn, integral_finsetSum T fun k _ ↦ Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum T fun m _ ↦ Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum T fun n _ ↦ Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _)]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum_i :
      (∑ m ∈ T, ∑ i : Fin 2, ∑ n ∈ T,
        ((m i : ℂ) * αu i k) * I * αv j m * αv j n * (if k + m + n = 0 then (1 : ℂ) else 0)) =
      ∑ m ∈ T, ∑ n ∈ T,
        (∑ i : Fin 2, (m i : ℂ) * αu i k) * I * αv j m * αv j n *
          (if k + m + n = 0 then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ by simp only [Finset.sum_mul]
  rw [hsum_i]
  let F : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ := fun m n ↦
    (∑ i : Fin 2, (m i : ℂ) * αu i k) * I * αv j m * αv j n *
      (if k + m + n = 0 then (1 : ℂ) else 0)
  change ∑ m ∈ T, ∑ n ∈ T, F m n = 0
  have hpair (m n : Fin 2 → ℤ) : F m n + F n m = 0 := by
    have hcomm : (k + n + m = 0) ↔ (k + m + n = 0) := by rw [show k + n + m = k + m + n by abel]
    dsimp only [F]; rw [if_congr hcomm rfl rfl]
    by_cases h0 : k + m + n = 0
    · simp only [h0, ↓reduceIte, mul_one]
      have hmn_i (i : Fin 2) : (m i : ℂ) + (n i : ℂ) = -(k i : ℂ) := by
        have hi := congrFun h0 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
        have hic : ((k i + m i + n i : ℤ) : ℂ) = 0 := by exact_mod_cast hi
        push_cast at hic; linear_combination hic
      have hsum_mn :
          (∑ i : Fin 2, (m i : ℂ) * αu i k) + (∑ i : Fin 2, (n i : ℂ) * αu i k) = 0 := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ i : Fin 2, ((m i : ℂ) * αu i k + (n i : ℂ) * αu i k)
              = ∑ i : Fin 2, ((m i : ℂ) + (n i : ℂ)) * αu i k :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          _ = -(∑ i : Fin 2, (k i : ℂ) * αu i k) := by
            simp_rw [hmn_i, neg_mul, Finset.sum_neg_distrib]
          _ = 0 := by rw [hdiv_uS k, neg_zero]
      linear_combination (I * αv j m * αv j n) * hsum_mn
    · simp [h0]
  have h2 : (2 : ℂ) * (∑ m ∈ T, ∑ n ∈ T, F m n) = 0 := by
    calc
      (2 : ℂ) * (∑ m ∈ T, ∑ n ∈ T, F m n)
          = (∑ m ∈ T, ∑ n ∈ T, F m n) + (∑ n ∈ T, ∑ m ∈ T, F m n) := by rw [Finset.sum_comm]; ring
      _ = ∑ m ∈ T, ∑ n ∈ T, (F m n + F n m) := by simp_rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hpair]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Skew-symmetry `b(u, v, v) = 0` of the periodic convective trilinear form on divergence-free
velocity fields `u, v ∈ NsSpaceV`. -/
theorem nsTrilinear_self_eq_zero (u v : NsSpaceV) : nsTrilinear u v v = 0 := by
  let evalMap : NsSpaceV × NsSpaceV → ℝ := fun p ↦ nsTrilinearCLM p.1 p.2 p.2
  have hcont : Continuous evalMap :=
    ((nsTrilinearCLM.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply
      continuous_snd
  have htend : Tendsto (fun S : Finset (Fin 2 → ℤ) ↦ evalMap (nsFreqTrunc S u, nsFreqTrunc S v))
      atTop (𝓝 (evalMap (u, v))) :=
    (hcont.tendsto (u, v)).comp ((tendsto_nsFreqTrunc u).prodMk_nhds (tendsto_nsFreqTrunc v))
  have hconst : (fun S : Finset (Fin 2 → ℤ) ↦ evalMap (nsFreqTrunc S u, nsFreqTrunc S v)) =
      fun _ ↦ (0 : ℝ) := funext fun S ↦ nsTrilinear_nsFreqTrunc_self_eq_zero S u v
  rw [hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Antisymmetry `b(u, v, w) = -b(u, w, v)` induced by `b(u, v + w, v + w) = 0`. -/
theorem nsTrilinear_swap_eq_neg (u v w : NsSpaceV) :
    nsTrilinear u v w = -nsTrilinear u w v := by
  have h0 := nsTrilinear_self_eq_zero u (v + w)
  rw [nsTrilinear_add_mid, nsTrilinear_add_right, nsTrilinear_add_right,
    nsTrilinear_self_eq_zero, nsTrilinear_self_eq_zero] at h0
  linarith

/-! ### 2. Weak Steady 2D Navier–Stokes Well-Posedness and Dense Local Lipschitzness -/

/-- Continuous Dirichlet inner-product bilinear form `(u, v) ↦ ⟪u, v⟫_𝕍` on `NsSpaceV`. -/
def nsDirichletCLM : NsSpaceV →L[ℝ] NsSpaceV →L[ℝ] ℝ := innerSL ℝ

@[simp]
theorem nsDirichletCLM_apply (u v : NsSpaceV) : nsDirichletCLM u v = ⟪u, v⟫_ℝ := rfl

theorem nsDirichletCLM_coercive (v : NsSpaceV) : 1 * ‖v‖ * ‖v‖ ≤ nsDirichletCLM v v := by
  rw [nsDirichletCLM_apply, real_inner_self_eq_norm_sq]; linarith

/-- Underlying algebraic bilinear Dirichlet form for `TauCeti.PDE` interoperability. -/
def nsDirichletLM : NsSpaceV →ₗ[ℝ] NsSpaceV →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪u, v⟫_ℝ)
    (fun _ _ _ ↦ inner_add_left _ _ _) (fun _ _ _ ↦ inner_smul_left _ _ _)
    (fun _ _ _ ↦ inner_add_right _ _ _) (fun _ _ _ ↦ inner_smul_right _ _ _)

/-- Underlying algebraic trilinear convective form for `TauCeti.PDE` interoperability. -/
def nsTrilinearLM : NsSpaceV →ₗ[ℝ] NsSpaceV →ₗ[ℝ] NsSpaceV →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ nsTrilinear u v w
          map_add' := nsTrilinear_add_right u v
          map_smul' := fun c w ↦ nsTrilinear_smul_right c u v w }
      map_add' := fun v₁ v₂ ↦ by ext w; exact nsTrilinear_add_mid u v₁ v₂ w
      map_smul' := fun c v ↦ by ext w; exact nsTrilinear_smul_mid c u v w }
  map_add' u₁ u₂ := by ext v w; exact nsTrilinear_add_left u₁ u₂ v w
  map_smul' c u := by ext v w; exact nsTrilinear_smul_left c u v w

/-- Variational weak solution predicate for steady 2D periodic incompressible Navier–Stokes on
`[0, 2π]²` with viscosity `ν` and zero-mean divergence-free forcing `f ∈ ℍ`. -/
def IsPeriodicWeakSteadyNSSolution (ν : ℝ) (f : nsSpaceH) (u : NsSpaceV) : Prop :=
  ∀ v : NsSpaceV, ν * ⟪u, v⟫_ℝ + nsTrilinear u u v = nsSpaceHToDualV f v

@[simp]
theorem isPeriodicWeakSteadyNSSolution_iff (ν : ℝ) (f : nsSpaceH) (u : NsSpaceV) :
    IsPeriodicWeakSteadyNSSolution ν f u ↔
      ∀ v : NsSpaceV, ν * ⟪u, v⟫_ℝ + nsTrilinear u u v = nsSpaceHToDualV f v := Iff.rfl

/-- Direct definitional bridge to `TauCeti.PDE.IsWeakSteadyNSSolution`. -/
theorem isPeriodicWeakSteadyNSSolution_iff_tauCeti (ν : ℝ) (f : nsSpaceH) (u : NsSpaceV) :
    IsPeriodicWeakSteadyNSSolution ν f u ↔
      TauCeti.PDE.IsWeakSteadyNSSolution nsDirichletLM nsTrilinearLM ν
        (nsSpaceHToDualV f).toLinearMap u := Iff.rfl

/-- Unconditional energy estimate `‖u‖_𝕍 ≤ ν⁻¹ ‖f‖_ℍ` for every weak steady Navier–Stokes
solution `u ∈ NsSpaceV`. -/
theorem norm_le_of_isPeriodicWeakSteadyNSSolution {ν : ℝ} (hν : 0 < ν) {f : nsSpaceH}
    {u : NsSpaceV} (hsol : IsPeriodicWeakSteadyNSSolution ν f u) :
    ‖u‖ ≤ ν⁻¹ * ‖f‖ := by
  have htest := hsol u
  rw [nsTrilinear_self_eq_zero, add_zero, real_inner_self_eq_norm_sq] at htest
  have hle : ν * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ :=
    htest.trans_le ((le_abs_self _).trans
      ((abs_real_inner_le_norm f (nsSpaceVToH u)).trans
        (mul_le_mul_of_nonneg_left (norm_nsSpaceVToH_le u) (norm_nonneg f))))
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; positivity
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    exact (le_inv_mul_iff₀ hν).mpr (by nlinarith)

/-- Domain-dependent small-data constant `c = 1 / (2 * nsConvectiveConst) > 0` on `[0, 2π]²`. -/
def nsSmallDataConst : ℝ := 1 / (2 * nsConvectiveConst)

theorem nsSmallDataConst_pos : 0 < nsSmallDataConst := by
  unfold nsSmallDataConst; have := nsConvectiveConst_pos; positivity

/-- Admissible small-forcing ball `𝔹_ν = {f ∈ ℍ : ‖f‖_ℍ ≤ c ν²}`. -/
def nsForcingBall (ν : ℝ) : Set nsSpaceH :=
  {f : nsSpaceH | ‖f‖ ≤ nsSmallDataConst * ν ^ 2}

@[simp]
theorem mem_nsForcingBall_iff (ν : ℝ) (f : nsSpaceH) :
    f ∈ nsForcingBall ν ↔ ‖f‖ ≤ nsSmallDataConst * ν ^ 2 := Iff.rfl

theorem zero_mem_nsForcingBall (ν : ℝ) : (0 : nsSpaceH) ∈ nsForcingBall ν := by
  rw [mem_nsForcingBall_iff, norm_zero]
  exact mul_nonneg nsSmallDataConst_pos.le (sq_nonneg ν)

/-- Small-data existence and unconditional uniqueness of weak steady 2D periodic Navier–Stokes
solutions via Lax–Milgram Oseen–Picard iteration (`TauCeti.PDE.hilbertOseenPicardMap`) and Banach
contraction. -/
theorem existsUnique_isPeriodicWeakSteadyNSSolution {ν : ℝ} (hν : 0 < ν) {f : nsSpaceH}
    (hf : f ∈ nsForcingBall ν) :
    ∃! u : NsSpaceV, IsPeriodicWeakSteadyNSSolution ν f u := by
  have hskew_clm : ∀ w v : NsSpaceV, nsTrilinearCLM w v v = 0 := nsTrilinear_self_eq_zero
  let g : NsSpaceV → NsSpaceV :=
    TauCeti.PDE.hilbertOseenPicardMap (A := nsDirichletCLM) (bStar := nsTrilinearCLM)
      hν zero_lt_one nsDirichletCLM_coercive hskew_clm (nsSpaceHToDualV f)
  have hg_spec (uPrev v : NsSpaceV) :
      ν * ⟪g uPrev, v⟫_ℝ + nsTrilinear uPrev (g uPrev) v = nsSpaceHToDualV f v :=
    TauCeti.PDE.hilbertOseenPicardMap_spec hν zero_lt_one nsDirichletCLM_coercive hskew_clm
      (nsSpaceHToDualV f) uPrev v
  have hg_bound (uPrev : NsSpaceV) : ‖g uPrev‖ ≤ ν⁻¹ * ‖f‖ := by
    have htest := hg_spec uPrev (g uPrev)
    rw [nsTrilinear_self_eq_zero, add_zero, real_inner_self_eq_norm_sq] at htest
    have hle : ν * ‖g uPrev‖ ^ 2 ≤ ‖f‖ * ‖g uPrev‖ :=
      htest.trans_le ((le_abs_self _).trans
        ((abs_real_inner_le_norm f _).trans
          (mul_le_mul_of_nonneg_left (norm_nsSpaceVToH_le _) (norm_nonneg f))))
    by_cases h0 : ‖g uPrev‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖g uPrev‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      exact (le_inv_mul_iff₀ hν).mpr (by nlinarith)
  have hκ_le : nsConvectiveConst * ν⁻¹ ^ 2 * ‖f‖ ≤ 1 / 2 := by
    have hf_le : ‖f‖ ≤ 1 / (2 * nsConvectiveConst) * ν ^ 2 := hf
    have hM : nsConvectiveConst ≠ 0 := nsConvectiveConst_pos.ne'
    calc
      nsConvectiveConst * ν⁻¹ ^ 2 * ‖f‖
          ≤ nsConvectiveConst * ν⁻¹ ^ 2 * (1 / (2 * nsConvectiveConst) * ν ^ 2) :=
        mul_le_mul_of_nonneg_left hf_le (by positivity [nsConvectiveConst_pos])
      _ = 1 / 2 := by field_simp [hM, hν.ne']
  have hg_lip (u₁ u₂ : NsSpaceV) : ‖g u₁ - g u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
    let e := g u₁ - g u₂
    have hsub : ν * (⟪g u₁, e⟫_ℝ - ⟪g u₂, e⟫_ℝ) +
        (nsTrilinear u₁ (g u₁) e - nsTrilinear u₂ (g u₂) e) = 0 := by
      linarith [hg_spec u₁ e, hg_spec u₂ e]
    have hinner : ⟪g u₁, e⟫_ℝ - ⟪g u₂, e⟫_ℝ = ‖e‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have htri : nsTrilinear u₁ (g u₁) e - nsTrilinear u₂ (g u₂) e =
        nsTrilinear (u₁ - u₂) (g u₂) e := by
      have hsplit : g u₁ = e + g u₂ := by simp [e]
      have hu1 : u₁ = (u₁ - u₂) + u₂ := by abel
      rw [hsplit, nsTrilinear_add_mid, nsTrilinear_self_eq_zero u₁ e, zero_add]
      conv_lhs => arg 1; rw [hu1]
      rw [nsTrilinear_add_left]; ring
    rw [hinner, htri] at hsub
    have hle : ν * ‖e‖ ^ 2 ≤ nsConvectiveConst * ‖u₁ - u₂‖ * (ν⁻¹ * ‖f‖) * ‖e‖ := by
      calc
        ν * ‖e‖ ^ 2 = -nsTrilinear (u₁ - u₂) (g u₂) e := by linarith
        _ ≤ |nsTrilinear (u₁ - u₂) (g u₂) e| := neg_le_abs _
        _ ≤ nsConvectiveConst * ‖u₁ - u₂‖ * ‖g u₂‖ * ‖e‖ := abs_nsTrilinear_le _ _ _
        _ ≤ nsConvectiveConst * ‖u₁ - u₂‖ * (ν⁻¹ * ‖f‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hg_bound u₂)
              (mul_nonneg nsConvectiveConst_pos.le (norm_nonneg _))) (norm_nonneg e)
    by_cases he0 : ‖e‖ = 0
    · change ‖e‖ ≤ _; rw [he0]; positivity
    · have hep : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
      have hmul : ν * ‖e‖ ≤ nsConvectiveConst * ‖u₁ - u₂‖ * (ν⁻¹ * ‖f‖) := by nlinarith
      have hinv : ‖e‖ ≤ (nsConvectiveConst * ν⁻¹ ^ 2 * ‖f‖) * ‖u₁ - u₂‖ := by
        have := (le_inv_mul_iff₀ hν).mpr hmul
        linarith [show ν⁻¹ * (nsConvectiveConst * ‖u₁ - u₂‖ * (ν⁻¹ * ‖f‖)) =
          (nsConvectiveConst * ν⁻¹ ^ 2 * ‖f‖) * ‖u₁ - u₂‖ by ring]
      exact hinv.trans (mul_le_mul_of_nonneg_right hκ_le (norm_nonneg _))
  have hContr : ContractingWith (1 / 2 : ℝ≥0) g :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      simpa [dist_eq_norm] using hg_lip u₁ u₂⟩
  refine ⟨hContr.fixedPoint g, fun v ↦ ?_, fun u hu ↦ ?_⟩
  · have hs := hg_spec (hContr.fixedPoint g) v
    rwa [show g (hContr.fixedPoint g) = hContr.fixedPoint g from hContr.fixedPoint_isFixedPt] at hs
  · exact hContr.fixedPoint_unique
      (TauCeti.PDE.eq_hilbertOseenPicardMap_of_isOseenPicardStep hν zero_lt_one
        nsDirichletCLM_coercive hskew_clm hu).symm

/-- Steady 2D periodic Navier–Stokes solution operator `f ↦ u_*(f)` on `nsForcingBall ν`. -/
def nsSteadySolution (ν : ℝ) (f : nsSpaceH) : NsSpaceV :=
  @dite _ (0 < ν ∧ f ∈ nsForcingBall ν) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_isPeriodicWeakSteadyNSSolution h.1 h.2))
    (fun _ ↦ 0)

theorem isPeriodicWeakSteadyNSSolution_nsSteadySolution {ν : ℝ} (hν : 0 < ν) {f : nsSpaceH}
    (hf : f ∈ nsForcingBall ν) :
    IsPeriodicWeakSteadyNSSolution ν f (nsSteadySolution ν f) := by
  rw [nsSteadySolution, dite_eq_left_of_eq_true (eq_true ⟨hν, hf⟩)]
  exact (Classical.choose_spec (existsUnique_isPeriodicWeakSteadyNSSolution hν hf)).1

theorem eq_nsSteadySolution_of_isPeriodicWeakSteadyNSSolution {ν : ℝ} (hν : 0 < ν) {f : nsSpaceH}
    (hf : f ∈ nsForcingBall ν) {u : NsSpaceV} (hu : IsPeriodicWeakSteadyNSSolution ν f u) :
    u = nsSteadySolution ν f := by
  rw [nsSteadySolution, dite_eq_left_of_eq_true (eq_true ⟨hν, hf⟩)]
  exact (Classical.choose_spec (existsUnique_isPeriodicWeakSteadyNSSolution hν hf)).2 u hu

@[simp]
theorem nsSteadySolution_zero {ν : ℝ} (hν : 0 < ν) : nsSteadySolution ν 0 = 0 :=
  (eq_nsSteadySolution_of_isPeriodicWeakSteadyNSSolution hν (zero_mem_nsForcingBall ν)
    fun v ↦ by simp [← nsTrilinearCLM_apply]).symm

/-- Global `(2 / ν)`-Lipschitz stability of `nsSteadySolution ν` across the closed small-forcing
ball `nsForcingBall ν`. -/
theorem norm_nsSteadySolution_sub_le {ν : ℝ} (hν : 0 < ν) {f₁ f₂ : nsSpaceH}
    (hf₁ : f₁ ∈ nsForcingBall ν) (hf₂ : f₂ ∈ nsForcingBall ν) :
    ‖nsSteadySolution ν f₁ - nsSteadySolution ν f₂‖ ≤ (2 / ν) * ‖f₁ - f₂‖ := by
  set u₁ := nsSteadySolution ν f₁
  set u₂ := nsSteadySolution ν f₂
  set e := u₁ - u₂
  have h1 := isPeriodicWeakSteadyNSSolution_nsSteadySolution hν hf₁ e
  have h2 := isPeriodicWeakSteadyNSSolution_nsSteadySolution hν hf₂ e
  have hdual_sub : nsSpaceHToDualV f₁ e - nsSpaceHToDualV f₂ e = nsSpaceHToDualV (f₁ - f₂) e :=
    (DFunLike.congr_fun (map_sub nsSpaceHToDualV f₁ f₂) e).symm
  have hsub : ν * (⟪u₁, e⟫_ℝ - ⟪u₂, e⟫_ℝ) + (nsTrilinear u₁ u₁ e - nsTrilinear u₂ u₂ e) =
      nsSpaceHToDualV (f₁ - f₂) e := by linarith
  have hinner : ⟪u₁, e⟫_ℝ - ⟪u₂, e⟫_ℝ = ‖e‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have htri : nsTrilinear u₁ u₁ e - nsTrilinear u₂ u₂ e = nsTrilinear e u₂ e := by
    have hu1_eq : u₁ = e + u₂ := by simp [e]
    conv_lhs => arg 1; arg 2; rw [hu1_eq]
    rw [nsTrilinear_add_mid, nsTrilinear_self_eq_zero u₁ e, zero_add]
    conv_lhs => arg 1; arg 1; rw [hu1_eq]
    rw [nsTrilinear_add_left]; ring
  rw [hinner, htri] at hsub
  have hu₂_norm : nsConvectiveConst * ‖u₂‖ ≤ ν / 2 := by
    have hu₂_le := norm_le_of_isPeriodicWeakSteadyNSSolution hν
      (isPeriodicWeakSteadyNSSolution_nsSteadySolution hν hf₂)
    have hf₂_le : ‖f₂‖ ≤ 1 / (2 * nsConvectiveConst) * ν ^ 2 := hf₂
    have hM : nsConvectiveConst ≠ 0 := nsConvectiveConst_pos.ne'
    calc
      nsConvectiveConst * ‖u₂‖ ≤ nsConvectiveConst * (ν⁻¹ * ‖f₂‖) :=
        mul_le_mul_of_nonneg_left hu₂_le nsConvectiveConst_pos.le
      _ ≤ nsConvectiveConst * (ν⁻¹ * (1 / (2 * nsConvectiveConst) * ν ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hf₂_le (inv_nonneg.mpr hν.le)) nsConvectiveConst_pos.le
      _ = ν / 2 := by field_simp [hM, hν.ne']
  have hbound : (ν / 2) * ‖e‖ ^ 2 ≤ ‖f₁ - f₂‖ * ‖e‖ := by
    have htri_bd : |nsTrilinear e u₂ e| ≤ (ν / 2) * ‖e‖ ^ 2 := by
      calc
        |nsTrilinear e u₂ e| ≤ nsConvectiveConst * ‖e‖ * ‖u₂‖ * ‖e‖ := abs_nsTrilinear_le e u₂ e
        _ = (nsConvectiveConst * ‖u₂‖) * ‖e‖ ^ 2 := by ring
        _ ≤ (ν / 2) * ‖e‖ ^ 2 := mul_le_mul_of_nonneg_right hu₂_norm (sq_nonneg ‖e‖)
    have hdual_bd : |nsSpaceHToDualV (f₁ - f₂) e| ≤ ‖f₁ - f₂‖ * ‖e‖ :=
      (abs_real_inner_le_norm (f₁ - f₂) (nsSpaceVToH e)).trans
        (mul_le_mul_of_nonneg_left (norm_nsSpaceVToH_le e) (norm_nonneg _))
    linarith [le_abs_self (nsSpaceHToDualV (f₁ - f₂) e), neg_le_abs (nsTrilinear e u₂ e)]
  by_cases he0 : ‖e‖ = 0
  · change ‖e‖ ≤ _; rw [he0]; positivity
  · have hep : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
    have hmul : (ν / 2) * ‖e‖ ≤ ‖f₁ - f₂‖ := by nlinarith
    exact ((le_div_iff₀' (half_pos hν)).mpr hmul).trans_eq (by ring)

theorem lipschitzOnWith_nsSteadySolution {ν : ℝ} (hν : 0 < ν) :
    LipschitzOnWith (Real.toNNReal (2 / ν)) (nsSteadySolution ν) (nsForcingBall ν) := by
  rw [lipschitzOnWith_iff_norm_sub_le, Real.coe_toNNReal _ (by positivity)]
  exact fun _ hf₁ _ hf₂ ↦ norm_nsSteadySolution_sub_le hν hf₁ hf₂

theorem locallyLipschitzOn_nsSteadySolution {ν : ℝ} (hν : 0 < ν) :
    LocallyLipschitzOn (nsForcingBall ν) (nsSteadySolution ν) :=
  locallyLipschitzOn_iff_forall_ball.mpr fun _ _ ↦
    ⟨1, zero_lt_one, Real.toNNReal (2 / ν),
      (lipschitzOnWith_nsSteadySolution hν).mono Set.inter_subset_left⟩

/-- Existence, uniqueness, and dense local Lipschitz stability of steady 2D periodic Navier–Stokes
solutions on `[0, 2π]²`: there exists a domain constant `c > 0` such that for every `ν > 0` and
every forcing `f ∈ 𝔹_ν = {f ∈ ℍ : ‖f‖_ℍ ≤ c ν²}`, the steady Navier–Stokes problem admits a
unique weak solution `nsSteadySolution ν f ∈ 𝕍`, and there exists a dense subset `H_ν ⊆ 𝔹_ν`
on which `f ↦ nsSteadySolution ν f` is locally Lipschitz. -/
theorem exists_smallData_steadyNS_and_dense_locallyLipschitz :
    ∃ c > 0, ∀ {ν : ℝ}, 0 < ν →
      let B_ν : Set nsSpaceH := {f : nsSpaceH | ‖f‖ ≤ c * ν ^ 2}
      (∀ f ∈ B_ν, IsPeriodicWeakSteadyNSSolution ν f (nsSteadySolution ν f) ∧
        ∀ u : NsSpaceV, IsPeriodicWeakSteadyNSSolution ν f u → u = nsSteadySolution ν f) ∧
      ∃ H_ν : Set nsSpaceH, H_ν ⊆ B_ν ∧
        Dense (Subtype.val ⁻¹' H_ν : Set B_ν) ∧
        LocallyLipschitzOn H_ν (nsSteadySolution ν) := by
  refine ⟨nsSmallDataConst, nsSmallDataConst_pos, fun {ν} hν ↦ ?_⟩
  refine ⟨fun f hf ↦ ⟨isPeriodicWeakSteadyNSSolution_nsSteadySolution hν hf,
      fun u hu ↦ eq_nsSteadySolution_of_isPeriodicWeakSteadyNSSolution hν hf hu⟩,
    nsForcingBall ν, Subset.rfl, ?_, locallyLipschitzOn_nsSteadySolution hν⟩
  change Dense (Subtype.val ⁻¹' nsForcingBall ν : Set (nsForcingBall ν))
  rw [show (Subtype.val ⁻¹' nsForcingBall ν : Set (nsForcingBall ν)) = Set.univ from
    Set.eq_univ_of_forall fun ⟨_, hf⟩ ↦ hf]
  exact dense_univ

/-! ### 3. Cell-Average Discretization `ℛ_h, ℰ_h` and Discrete Implicit Realizability -/

/-- Measurable finite-volume cell partition `Ω_h = {C_i}_{i=1}^{N_h}` of `[0, 2π]²` into `N_h`
pairwise `nsBoxMeasure`-almost-disjoint cells of positive area covering `[0, 2π]²` almost
everywhere. -/
structure CellPartition2D (N_h : ℕ) where
  /-- Measurable cell subsets `C_i ⊆ UnitAddTorus (Fin 2)`. -/
  cell : Fin N_h → Set (UnitAddTorus (Fin 2))
  /-- Measurability of every cell `C_i`. -/
  measurableSet_cell : ∀ i : Fin N_h, MeasurableSet (cell i)
  /-- Pairwise almost-everywhere disjointness of distinct cells. -/
  aeDisjoint : Pairwise (AEDisjoint nsBoxMeasure on cell)
  /-- Almost-everywhere covering of `[0, 2π]²`. -/
  ae_mem_iUnion : ∀ᵐ x ∂nsBoxMeasure, x ∈ ⋃ i : Fin N_h, cell i
  /-- Strictly positive Lebesgue measure `|C_i| > 0` of every cell. -/
  measure_real_pos : ∀ i : Fin N_h, 0 < nsBoxMeasure.real (cell i)

/-- Cell-area-weighted squared discrete norm `‖y‖²_{ℓ²_h} = ∑_i |C_i| |y_i|²` on `ℝ^{N_h}`. -/
def cellWeightedNormSqScalar {N_h : ℕ} (P : CellPartition2D N_h)
    (y : EuclideanSpace ℝ (Fin N_h)) : ℝ :=
  ∑ i : Fin N_h, nsBoxMeasure.real (P.cell i) * (y i) ^ 2

/-- Cell-area-weighted squared discrete norm `‖x‖²_{ℓ²_h} = ∑_i |C_i| |x_i|²` on
`ℝ^{N_h × 2}` (indexed via `finProdFinEquiv : Fin N_h × Fin 2 ≃ Fin (N_h * 2)`). -/
def cellWeightedNormSqVec {N_h : ℕ} (P : CellPartition2D N_h)
    (x : EuclideanSpace ℝ (Fin (N_h * 2))) : ℝ :=
  ∑ i : Fin N_h, nsBoxMeasure.real (P.cell i) * ∑ j : Fin 2, (x (finProdFinEquiv (i, j))) ^ 2

/-- Cell-average scalar restriction `(ℛ_h ω)_i = |C_i|⁻¹ ∫_{C_i} ω(ξ) dξ`. -/
def cellRestrictionScalar {N_h : ℕ} (P : CellPartition2D N_h) (ω : Lp ℝ 2 nsBoxMeasure) :
    EuclideanSpace ℝ (Fin N_h) :=
  WithLp.toLp 2 fun i : Fin N_h ↦
    (nsBoxMeasure.real (P.cell i))⁻¹ * ∫ x in P.cell i, ω x ∂nsBoxMeasure

@[simp]
theorem cellRestrictionScalar_apply {N_h : ℕ} (P : CellPartition2D N_h)
    (ω : Lp ℝ 2 nsBoxMeasure) (i : Fin N_h) :
    cellRestrictionScalar P ω i =
      (nsBoxMeasure.real (P.cell i))⁻¹ * ∫ x in P.cell i, ω x ∂nsBoxMeasure := rfl

/-- Jensen / Cauchy–Schwarz contractive norm bound `‖ℛ_h(ω)‖²_{ℓ²_h} ≤ ‖ω‖²_{L²(Ω)}`. -/
theorem cellWeightedNormSqScalar_cellRestrictionScalar_le {N_h : ℕ} (P : CellPartition2D N_h)
    (ω : Lp ℝ 2 nsBoxMeasure) :
    cellWeightedNormSqScalar P (cellRestrictionScalar P ω) ≤ ‖ω‖ ^ 2 := by
  have hcell_le (i : Fin N_h) :
      nsBoxMeasure.real (P.cell i) * (cellRestrictionScalar P ω i) ^ 2 ≤
        ∫ x in P.cell i, (ω x) ^ 2 ∂nsBoxMeasure := by
    have hfin := measure_ne_top nsBoxMeasure (P.cell i)
    have hmem_ind := MemLp.indicator (P.measurableSet_cell i).nullMeasurableSet (Lp.memLp ω)
    let e_i : Lp ℝ 2 nsBoxMeasure := indicatorConstLp 2 (P.measurableSet_cell i) hfin (1 : ℝ)
    let ω_i : Lp ℝ 2 nsBoxMeasure := hmem_ind.toLp ((P.cell i).indicator ω)
    have hinner : ⟪e_i, ω_i⟫_ℝ = ∫ x in P.cell i, ω x ∂nsBoxMeasure := by
      rw [L2.inner_indicatorConstLp_one (P.measurableSet_cell i) hfin ω_i]
      refine setIntegral_congr_ae (P.measurableSet_cell i) ?_
      filter_upwards [hmem_ind.coeFn_toLp] with x hx hxC
      simpa [ω_i, Set.indicator_of_mem hxC] using hx
    have hnorm_ei : ‖e_i‖ ^ 2 = nsBoxMeasure.real (P.cell i) := by
      rw [← real_inner_self_eq_norm_sq,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (P.measurableSet_cell i)
          (P.measurableSet_cell i) hfin hfin, Set.inter_self]
    have hnorm_ωi : ‖ω_i‖ ^ 2 = ∫ x in P.cell i, (ω x) ^ 2 ∂nsBoxMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator (P.measurableSet_cell i)]
      refine integral_congr_ae (hmem_ind.coeFn_toLp.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, ω_i] at hx ⊢
      rw [hx]; by_cases hxC : x ∈ P.cell i <;> simp [hxC, sq]
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e_i ω_i) 2
    rw [sq_abs, mul_pow, hinner, hnorm_ei, hnorm_ωi] at hcs
    have hm_pos := P.measure_real_pos i
    calc
      nsBoxMeasure.real (P.cell i) * (cellRestrictionScalar P ω i) ^ 2
          = (nsBoxMeasure.real (P.cell i))⁻¹ * (∫ x in P.cell i, ω x ∂nsBoxMeasure) ^ 2 := by
        rw [cellRestrictionScalar_apply]; field_simp [hm_pos.ne']
      _ ≤ (nsBoxMeasure.real (P.cell i))⁻¹ *
            (nsBoxMeasure.real (P.cell i) * ∫ x in P.cell i, (ω x) ^ 2 ∂nsBoxMeasure) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm_pos.le)
      _ = ∫ x in P.cell i, (ω x) ^ 2 ∂nsBoxMeasure := inv_mul_cancel_left₀ hm_pos.ne' _
  have hint_sq : Integrable (fun x ↦ (ω x) ^ 2) nsBoxMeasure :=
    ((Lp.memLp ω).integrable_mul (Lp.memLp ω)).congr (Eventually.of_forall fun x ↦ by simp [sq])
  calc
    cellWeightedNormSqScalar P (cellRestrictionScalar P ω)
        ≤ ∑ i : Fin N_h, ∫ x in P.cell i, (ω x) ^ 2 ∂nsBoxMeasure :=
      Finset.sum_le_sum fun i _ ↦ hcell_le i
    _ = ∫ x, (ω x) ^ 2 ∂nsBoxMeasure := by
      rw [integral_eq_setIntegral P.ae_mem_iUnion,
        integral_iUnion_ae (fun i ↦ (P.measurableSet_cell i).nullMeasurableSet) P.aeDisjoint
          hint_sq.integrableOn, tsum_fintype]
    _ = ‖ω‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

theorem norm_cellRestrictionScalar_le {N_h : ℕ} (P : CellPartition2D N_h)
    (ω : Lp ℝ 2 nsBoxMeasure) :
    ‖cellRestrictionScalar P ω‖ ≤
      Real.sqrt (∑ i : Fin N_h, (nsBoxMeasure.real (P.cell i))⁻¹) * ‖ω‖ := by
  let C : ℝ := Real.sqrt (∑ i : Fin N_h, (nsBoxMeasure.real (P.cell i))⁻¹)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hsq : ‖cellRestrictionScalar P ω‖ ^ 2 ≤ (C * ‖ω‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (P.measure_real_pos i).le),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hsingle : nsBoxMeasure.real (P.cell i) * (cellRestrictionScalar P ω i) ^ 2 ≤ ‖ω‖ ^ 2 :=
      (Finset.single_le_sum
        (f := fun k : Fin N_h ↦ nsBoxMeasure.real (P.cell k) * (cellRestrictionScalar P ω k) ^ 2)
        (fun k _ ↦ mul_nonneg (P.measure_real_pos k).le (sq_nonneg _))
        (Finset.mem_univ i)).trans (cellWeightedNormSqScalar_cellRestrictionScalar_le P ω)
    exact (le_inv_mul_iff₀ (P.measure_real_pos i)).mpr hsingle
  nlinarith [norm_nonneg (cellRestrictionScalar P ω), mul_nonneg hC (norm_nonneg ω)]

/-- Continuous linear cell-average scalar restriction operator
`ℛ_h : L²([0, 2π]²) →L[ℝ] ℝ^{N_h}`. -/
def cellRestrictionScalarCLM {N_h : ℕ} (P : CellPartition2D N_h) :
    Lp ℝ 2 nsBoxMeasure →L[ℝ] EuclideanSpace ℝ (Fin N_h) :=
  LinearMap.mkContinuous
    { toFun := cellRestrictionScalar P
      map_add' := fun ω₁ ω₂ ↦ by
        ext i
        change (nsBoxMeasure.real (P.cell i))⁻¹ * ∫ x in P.cell i, (ω₁ + ω₂) x ∂nsBoxMeasure =
          (nsBoxMeasure.real (P.cell i))⁻¹ * ∫ x in P.cell i, ω₁ x ∂nsBoxMeasure +
            (nsBoxMeasure.real (P.cell i))⁻¹ * ∫ x in P.cell i, ω₂ x ∂nsBoxMeasure
        have h1 : IntegrableOn ω₁ (P.cell i) nsBoxMeasure :=
          ((Lp.memLp ω₁).integrable one_le_two).integrableOn
        have h2 : IntegrableOn ω₂ (P.cell i) nsBoxMeasure :=
          ((Lp.memLp ω₂).integrable one_le_two).integrableOn
        have hae : (fun x ↦ (ω₁ + ω₂) x) =ᵐ[nsBoxMeasure.restrict (P.cell i)]
            fun x ↦ ω₁ x + ω₂ x :=
          ae_restrict_of_ae (Lp.coeFn_add ω₁ ω₂)
        rw [integral_congr_ae hae, integral_add h1 h2, mul_add]
      map_smul' := fun c ω ↦ by
        ext i
        change (nsBoxMeasure.real (P.cell i))⁻¹ * ∫ x in P.cell i, (c • ω) x ∂nsBoxMeasure =
          c * ((nsBoxMeasure.real (P.cell i))⁻¹ * ∫ x in P.cell i, ω x ∂nsBoxMeasure)
        have hae : (fun x ↦ (c • ω) x) =ᵐ[nsBoxMeasure.restrict (P.cell i)]
            fun x ↦ c * ω x :=
          ae_restrict_of_ae ((Lp.coeFn_smul c ω).mono fun x hx ↦ hx)
        rw [integral_congr_ae hae, integral_const_mul]; ring }
    (Real.sqrt (∑ i : Fin N_h, (nsBoxMeasure.real (P.cell i))⁻¹))
    (norm_cellRestrictionScalar_le P)

@[simp]
theorem cellRestrictionScalarCLM_apply {N_h : ℕ} (P : CellPartition2D N_h)
    (ω : Lp ℝ 2 nsBoxMeasure) :
    cellRestrictionScalarCLM P ω = cellRestrictionScalar P ω := rfl

/-- Weighted Lipschitz bound `‖ℛ_h(ω) - ℛ_h(ω')‖²_{ℓ²_h} ≤ ‖ω - ω'‖²_{L²(Ω)}`. -/
theorem cellWeightedNormSqScalar_cellRestrictionScalar_sub_le {N_h : ℕ} (P : CellPartition2D N_h)
    (ω ω' : Lp ℝ 2 nsBoxMeasure) :
    cellWeightedNormSqScalar P (cellRestrictionScalarCLM P ω - cellRestrictionScalarCLM P ω') ≤
      ‖ω - ω'‖ ^ 2 := by
  rw [← map_sub]; exact cellWeightedNormSqScalar_cellRestrictionScalar_le P (ω - ω')

/-- Continuous linear cell-average vector restriction operator
`ℛ_h : L²([0, 2π]²)² →L[ℝ] ℝ^{N_h × 2}`. -/
def cellRestrictionVecCLM {N_h : ℕ} (P : CellPartition2D N_h) :
    L2Vec2D →L[ℝ] EuclideanSpace ℝ (Fin (N_h * 2)) :=
  let C : ℝ := Real.sqrt (∑ i : Fin N_h, (nsBoxMeasure.real (P.cell i))⁻¹)
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 fun ij : Fin (N_h * 2) ↦
        cellRestrictionScalarCLM P (f.ofLp (finProdFinEquiv.symm ij).2) (finProdFinEquiv.symm ij).1
      map_add' := fun _ _ ↦ by ext ij; simp [map_add]
      map_smul' := fun _ _ ↦ by ext ij; simp [map_smul] }
    C fun f ↦ by
      let v : EuclideanSpace ℝ (Fin (N_h * 2)) := WithLp.toLp 2 fun ij : Fin (N_h * 2) ↦
        cellRestrictionScalarCLM P (f.ofLp (finProdFinEquiv.symm ij).2) (finProdFinEquiv.symm ij).1
      change ‖v‖ ≤ C * ‖f‖
      have hsq : ‖v‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
        simp only [v, Equiv.symm_apply_apply, cellRestrictionScalarCLM_apply]
        calc
          ∑ j : Fin 2, ∑ i : Fin N_h, ‖cellRestrictionScalar P (f.ofLp j) i‖ ^ 2
              ≤ ∑ j : Fin 2, (C * ‖f.ofLp j‖) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← EuclideanSpace.norm_sq_eq]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_cellRestrictionScalar_le P (f.ofLp j)) 2
          _ = C ^ 2 * ∑ j : Fin 2, ‖f.ofLp j‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
          _ = (C * ‖f‖) ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2, mul_pow]
      nlinarith [norm_nonneg v, mul_nonneg (show 0 ≤ C from Real.sqrt_nonneg _) (norm_nonneg f)]

/-- Continuous linear piecewise-constant scalar lifting operator `ℰ_h : ℝ^{N_h} →L[ℝ] L²(Ω)`. -/
def cellLiftingScalarCLM {N_h : ℕ} (P : CellPartition2D N_h) :
    EuclideanSpace ℝ (Fin N_h) →L[ℝ] Lp ℝ 2 nsBoxMeasure :=
  ∑ i : Fin N_h, (EuclideanSpace.proj i).smulRight
    (indicatorConstLp 2 (P.measurableSet_cell i) (measure_ne_top nsBoxMeasure (P.cell i)) (1 : ℝ))

theorem cellLiftingScalarCLM_apply {N_h : ℕ} (P : CellPartition2D N_h)
    (y : EuclideanSpace ℝ (Fin N_h)) :
    cellLiftingScalarCLM P y = ∑ i : Fin N_h, y i •
      indicatorConstLp 2 (P.measurableSet_cell i) (measure_ne_top nsBoxMeasure (P.cell i))
        (1 : ℝ) := by simp [cellLiftingScalarCLM]

/-- Exact weighted norm isometry `‖ℰ_h(y)‖²_{L²(Ω)} = ∑_i |C_i| |y_i|² = ‖y‖²_{ℓ²_h}`. -/
theorem norm_sq_cellLiftingScalar_eq {N_h : ℕ} (P : CellPartition2D N_h)
    (y : EuclideanSpace ℝ (Fin N_h)) :
    ‖cellLiftingScalarCLM P y‖ ^ 2 = cellWeightedNormSqScalar P y := by
  rw [← real_inner_self_eq_norm_sq, cellLiftingScalarCLM_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (P.measurableSet_cell i)
        (P.measurableSet_cell i) (measure_ne_top _ _) (measure_ne_top _ _), Set.inter_self]; ring
  · intro k _ hki
    rw [inner_smul_left, inner_smul_right,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (P.measurableSet_cell i)
        (P.measurableSet_cell k) (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [Measure.real, show nsBoxMeasure (P.cell i ∩ P.cell k) = 0 from P.aeDisjoint (Ne.symm hki)]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Right-inverse property `ℛ_h (ℰ_h y) = y` for cell-average restriction and lifting. -/
@[simp]
theorem cellRestrictionScalar_cellLiftingScalar {N_h : ℕ} (P : CellPartition2D N_h)
    (y : EuclideanSpace ℝ (Fin N_h)) :
    cellRestrictionScalar P (cellLiftingScalarCLM P y) = y := by
  ext i
  rw [cellRestrictionScalar_apply,
    ← L2.inner_indicatorConstLp_one (P.measurableSet_cell i) (measure_ne_top _ _),
    cellLiftingScalarCLM_apply, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (P.measurableSet_cell i) (P.measurableSet_cell i) (measure_ne_top _ _) (measure_ne_top _ _),
      Set.inter_self, mul_comm (y i), inv_mul_cancel_left₀ (P.measure_real_pos i).ne']
  · intro k _ hki
    rw [inner_smul_right, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (P.measurableSet_cell i) (P.measurableSet_cell k) (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [Measure.real, show nsBoxMeasure (P.cell i ∩ P.cell k) = 0 from P.aeDisjoint (Ne.symm hki)]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Continuous linear piecewise-constant vector lifting `ℰ_h : ℝ^{N_h × 2} →L[ℝ] L²(Ω)²`. -/
def cellLiftingVecCLM {N_h : ℕ} (P : CellPartition2D N_h) :
    EuclideanSpace ℝ (Fin (N_h * 2)) →L[ℝ] L2Vec2D :=
  let slice (j : Fin 2) : EuclideanSpace ℝ (Fin (N_h * 2)) →L[ℝ] EuclideanSpace ℝ (Fin N_h) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin N_h ↦ x (finProdFinEquiv (i, j))
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
      1 fun x ↦ by
        rw [one_mul]
        let s : EuclideanSpace ℝ (Fin N_h) :=
          WithLp.toLp 2 fun i : Fin N_h ↦ x (finProdFinEquiv (i, j))
        change ‖s‖ ≤ ‖x‖
        have hsq : ‖s‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
            Fintype.sum_prod_type_right]
          exact Finset.single_le_sum
            (f := fun r : Fin 2 ↦ ∑ i : Fin N_h, ‖x (finProdFinEquiv (i, r))‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        nlinarith [norm_nonneg s, norm_nonneg x]
  let liftComp (j : Fin 2) : EuclideanSpace ℝ (Fin (N_h * 2)) →L[ℝ] Lp ℝ 2 nsBoxMeasure :=
    (cellLiftingScalarCLM P).comp (slice j)
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin 2 ↦ liftComp j x
      map_add' := fun _ _ ↦ by ext j; simp [map_add]
      map_smul' := fun _ _ ↦ by ext j; simp [map_smul] }
    (‖liftComp 0‖ + ‖liftComp 1‖) fun x ↦ by
      let w : L2Vec2D := WithLp.toLp 2 fun j : Fin 2 ↦ liftComp j x
      change ‖w‖ ≤ (‖liftComp 0‖ + ‖liftComp 1‖) * ‖x‖
      have hsq : ‖w‖ ^ 2 ≤ ((‖liftComp 0‖ + ‖liftComp 1‖) * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [w]
        have h0_sq := pow_le_pow_left₀ (norm_nonneg _) ((liftComp 0).le_opNorm x) 2
        have h1_sq := pow_le_pow_left₀ (norm_nonneg _) ((liftComp 1).le_opNorm x) 2
        have hcross : 0 ≤ 2 * (‖liftComp 0‖ * ‖liftComp 1‖ * ‖x‖ ^ 2) := by positivity
        nlinarith
      nlinarith [norm_nonneg w,
        mul_nonneg (add_nonneg (norm_nonneg (liftComp 0)) (norm_nonneg (liftComp 1)))
          (norm_nonneg x)]

@[simp]
theorem cellLiftingVecCLM_ofLp {N_h : ℕ} (P : CellPartition2D N_h)
    (x : EuclideanSpace ℝ (Fin (N_h * 2))) (j : Fin 2) :
    (cellLiftingVecCLM P x).ofLp j =
      cellLiftingScalarCLM P (WithLp.toLp 2 fun i : Fin N_h ↦ x (finProdFinEquiv (i, j))) := rfl

/-- Exact weighted vector norm isometry `‖ℰ_h(x)‖²_{L²(Ω)} = ∑_i |C_i| |x_i|² = ‖x‖²_{ℓ²_h}`. -/
theorem norm_sq_cellLiftingVec_eq {N_h : ℕ} (P : CellPartition2D N_h)
    (x : EuclideanSpace ℝ (Fin (N_h * 2))) :
    ‖cellLiftingVecCLM P x‖ ^ 2 = cellWeightedNormSqVec P x := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [cellLiftingVecCLM_ofLp, norm_sq_cellLiftingScalar_eq, cellWeightedNormSqScalar]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Discrete admissible forcing domain `𝒳_{ν, h} = {x ∈ ℝ^{N_h × 2} : 𝒫(ℰ_h(x)) ∈ H_ν}`. -/
def nsDiscreteDomain {N_h : ℕ} (P : CellPartition2D N_h) (H_ν : Set nsSpaceH) :
    Set (EuclideanSpace ℝ (Fin (N_h * 2))) :=
  {x | lerayProj (cellLiftingVecCLM P x) ∈ H_ν}

@[simp]
theorem mem_nsDiscreteDomain_iff {N_h : ℕ} (P : CellPartition2D N_h) (H_ν : Set nsSpaceH)
    (x : EuclideanSpace ℝ (Fin (N_h * 2))) :
    x ∈ nsDiscreteDomain P H_ν ↔ lerayProj (cellLiftingVecCLM P x) ∈ H_ν := Iff.rfl

/-- Discretized steady Navier–Stokes forcing-to-vorticity operator
`ℱ₂ = ℛ_h ∘ (∇ ×) ∘ u_* ∘ 𝒫 ∘ ℰ_h : ℝ^{N_h × 2} → ℝ^{N_h}`. -/
def nsDiscreteMap {N_h : ℕ} (P : CellPartition2D N_h) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin (N_h * 2))) : EuclideanSpace ℝ (Fin N_h) :=
  cellRestrictionScalarCLM P (vorticity2D (nsSteadySolution ν (lerayProj (cellLiftingVecCLM P x))))

theorem nsDiscreteMap_def {N_h : ℕ} (P : CellPartition2D N_h) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin (N_h * 2))) :
    nsDiscreteMap P ν x =
      cellRestrictionScalarCLM P
        (vorticity2D (nsSteadySolution ν (lerayProj (cellLiftingVecCLM P x)))) := rfl

/-- Local Lipschitzness and regular implicit operator realizability of the discretized steady 2D
Navier–Stokes forcing-to-vorticity map `ℱ₂`: whenever `f ↦ nsSteadySolution ν f` is locally
Lipschitz on `H_ν ⊆ ℍ` (in particular for `H_ν = nsForcingBall ν` when `ν > 0`), `nsDiscreteMap P ν`
is locally Lipschitz on `nsDiscreteDomain P H_ν` and is the unique fixed-point map of a regular
implicit operator `G`. -/
theorem locallyLipschitzOn_and_exists_regularImplicitOp_nsDiscreteMap {N_h : ℕ}
    (P : CellPartition2D N_h) (ν : ℝ) {H_ν : Set nsSpaceH}
    (hLip : LocallyLipschitzOn H_ν (nsSteadySolution ν)) :
    LocallyLipschitzOn (nsDiscreteDomain P H_ν) (nsDiscreteMap P ν) ∧
    ∃ G : EuclideanSpace ℝ (Fin N_h) → EuclideanSpace ℝ (Fin (N_h * 2)) →
        EuclideanSpace ℝ (Fin N_h),
      IsRegularImplicitOp (nsDiscreteDomain P H_ν) G ∧
      ∀ x ∈ nsDiscreteDomain P H_ν, ∀ y : EuclideanSpace ℝ (Fin N_h),
        G y x = y ↔ y = nsDiscreteMap P ν x := by
  let A : EuclideanSpace ℝ (Fin (N_h * 2)) →L[ℝ] nsSpaceH :=
    lerayProj.comp (cellLiftingVecCLM P)
  let B : NsSpaceV →L[ℝ] EuclideanSpace ℝ (Fin N_h) :=
    (cellRestrictionScalarCLM P).comp vorticity2D
  have hloc : LocallyLipschitzOn (nsDiscreteDomain P H_ν) (nsDiscreteMap P ν) := by
    rw [locallyLipschitzOn_iff_forall_ball] at hLip ⊢
    intro x₀ hx₀
    obtain ⟨δ_f, hδ_f_pos, L_S, hL_S⟩ := hLip (A x₀) hx₀
    let cA : ℝ := ‖A‖ + 1
    have hcA_pos : 0 < cA := by positivity
    let δ : ℝ := δ_f / cA
    let K : ℝ≥0 := ‖B‖₊ * L_S * ‖A‖₊
    refine ⟨δ, div_pos hδ_f_pos hcA_pos, K,
      lipschitzOnWith_iff_norm_sub_le.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hA_ball {x : EuclideanSpace ℝ (Fin (N_h * 2))}
        (hx : x ∈ nsDiscreteDomain P H_ν ∩ Metric.ball x₀ δ) :
        A x ∈ H_ν ∩ Metric.ball (A x₀) δ_f := by
      refine ⟨hx.1, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
      have hlt : ‖x - x₀‖ < δ_f / cA := by simpa [Metric.mem_ball, dist_eq_norm, δ] using hx.2
      calc
        ‖A (x - x₀)‖ ≤ ‖A‖ * ‖x - x₀‖ := A.le_opNorm _
        _ ≤ cA * ‖x - x₀‖ := by gcongr; dsimp [cA]; linarith
        _ < cA * (δ_f / cA) := mul_lt_mul_of_pos_left hlt hcA_pos
        _ = δ_f := mul_div_cancel₀ δ_f hcA_pos.ne'
    have hS_bd := lipschitzOnWith_iff_norm_sub_le.mp hL_S (A x₁) (hA_ball hx₁) (A x₂) (hA_ball hx₂)
    calc
      ‖nsDiscreteMap P ν x₁ - nsDiscreteMap P ν x₂‖
          = ‖B (nsSteadySolution ν (A x₁) - nsSteadySolution ν (A x₂))‖ := by rw [map_sub]; rfl
      _ ≤ ‖B‖ * ‖nsSteadySolution ν (A x₁) - nsSteadySolution ν (A x₂)‖ := B.le_opNorm _
      _ ≤ ‖B‖ * ((L_S : ℝ) * ‖A x₁ - A x₂‖) := mul_le_mul_of_nonneg_left hS_bd (norm_nonneg B)
      _ ≤ ‖B‖ * ((L_S : ℝ) * (‖A‖ * ‖x₁ - x₂‖)) := by
        rw [← map_sub A]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (A.le_opNorm _) L_S.coe_nonneg) (norm_nonneg B)
      _ = (K : ℝ) * ‖x₁ - x₂‖ := by simp only [K, NNReal.coe_mul, coe_nnNorm]; ring
  obtain ⟨G, hG_reg, hG_fix, _⟩ := exists_isRegularImplicitOp_of_locallyLipschitzOn hloc
  exact ⟨hloc, G, hG_reg, hG_fix⟩

/-- Unconditional discrete steady 2D Navier–Stokes expressivity result on the small-data forcing
ball `nsForcingBall ν` for any `ν > 0`: `nsDiscreteMap P ν` is locally Lipschitz on
`nsDiscreteDomain P (nsForcingBall ν)` and is realized as the unique fixed-point map of a regular
implicit operator `G` with global Picard iterate convergence. -/
theorem coro_ns_discrete {N_h : ℕ} (P : CellPartition2D N_h) {ν : ℝ} (hν : 0 < ν) :
    LocallyLipschitzOn (nsDiscreteDomain P (nsForcingBall ν)) (nsDiscreteMap P ν) ∧
    ∃ G : EuclideanSpace ℝ (Fin N_h) → EuclideanSpace ℝ (Fin (N_h * 2)) →
        EuclideanSpace ℝ (Fin N_h),
      IsRegularImplicitOp (nsDiscreteDomain P (nsForcingBall ν)) G ∧
      (∀ x ∈ nsDiscreteDomain P (nsForcingBall ν), ∀ y : EuclideanSpace ℝ (Fin N_h),
        G y x = y ↔ y = nsDiscreteMap P ν x) ∧
      (∀ x ∈ nsDiscreteDomain P (nsForcingBall ν), ∀ y₀ : EuclideanSpace ℝ (Fin N_h),
        Tendsto (implicitIterate G y₀ x) atTop (𝓝 (nsDiscreteMap P ν x))) := by
  have hloc := (locallyLipschitzOn_and_exists_regularImplicitOp_nsDiscreteMap P ν
    (locallyLipschitzOn_nsSteadySolution hν)).1
  exact ⟨hloc, exists_isRegularImplicitOp_of_locallyLipschitzOn hloc⟩

/-! ### 4. Concrete Uniform `M × M` Torus Grid Partition and Non-Vacuity Witness -/

/-- One-dimensional half-open arc `((a / M), ((a + 1) / M)]` on `UnitAddCircle`. -/
def torusGridArc (M : ℕ) (a : Fin M) : Set UnitAddCircle :=
  (AddCircle.measurableEquivIoc 1 0) ⁻¹'
    (Subtype.val ⁻¹' Set.Ioc ((a : ℝ) / M) (((a : ℝ) + 1) / M))

theorem measurableSet_torusGridArc (M : ℕ) (a : Fin M) : MeasurableSet (torusGridArc M a) :=
  (measurableSet_Ioc.preimage measurable_subtype_coe).preimage
    (AddCircle.measurableEquivIoc 1 0).measurable

theorem disjoint_torusGridArc {M : ℕ} {a b : Fin M} (hab : a ≠ b) :
    Disjoint (torusGridArc M a) (torusGridArc M b) :=
  Set.disjoint_left.mpr fun z hza hzb ↦ by
    simp only [torusGridArc, Set.mem_preimage, Set.mem_Ioc] at hza hzb
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · linarith [hza.2, hzb.1,
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt : (a : ℝ) + 1 ≤ b) hM0]
    · linarith [hzb.2, hza.1,
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt : (b : ℝ) + 1 ≤ a) hM0]

theorem iUnion_torusGridArc {M : ℕ} (hM : 0 < M) :
    (⋃ a : Fin M, torusGridArc M a) = Set.univ := by
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  set t : ℝ := ((AddCircle.measurableEquivIoc 1 0) z).1
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa only [zero_add] using ((AddCircle.measurableEquivIoc 1 0) z).2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let c : ℕ := ⌈t * M⌉₊
  have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ht.1 hM_pos)).ne'
  have hc_le : c ≤ M := Nat.ceil_le.mpr (by nlinarith [ht.2])
  refine ⟨⟨c - 1, by omega⟩, ?_⟩
  simp only [torusGridArc, Set.mem_preimage, Set.mem_Ioc]
  have hlt1 : ((c - 1 : ℕ) : ℝ) < t * M := Nat.lt_ceil.mp (show c - 1 < ⌈t * M⌉₊ by omega)
  have hle2 : t * M ≤ ((c - 1 : ℕ) : ℝ) + 1 := by
    rw [show ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) by exact_mod_cast Nat.sub_add_cancel hc_pos]
    exact Nat.le_ceil (t * M)
  exact ⟨(div_lt_iff₀ hM_pos).mpr hlt1, (le_div_iff₀ hM_pos).mpr hle2⟩

theorem volume_torusGridArc {M : ℕ} (hM : 0 < M) (a : Fin M) :
    (volume : Measure UnitAddCircle) (torusGridArc M a) = ENNReal.ofReal (1 / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [AddCircle.add_projection_respects_measure 1 0 (measurableSet_torusGridArc M a)]
  have hinter : QuotientAddGroup.mk ⁻¹' torusGridArc M a ∩ Set.Ioc 0 (0 + 1) =
      Set.Ioc ((a : ℝ) / M) (((a : ℝ) + 1) / M) := by
    ext x; simp only [zero_add, Set.mem_inter_iff, Set.mem_preimage, torusGridArc, Set.mem_Ioc]
    refine ⟨fun ⟨hx_arc, hx01⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have heq : ((AddCircle.measurableEquivIoc 1 0) (x : UnitAddCircle)).1 = x :=
        congrArg Subtype.val
          (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) ⟨hx01.1, by linarith [hx01.2]⟩)
      rwa [heq] at hx_arc
    · have hx01 : 0 < x ∧ x ≤ 1 := ⟨lt_of_le_of_lt (by positivity) hx.1,
        hx.2.trans ((div_le_one hM_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt a.isLt))⟩
      have heq : ((AddCircle.measurableEquivIoc 1 0) (x : UnitAddCircle)).1 = x :=
        congrArg Subtype.val
          (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) ⟨hx01.1, by linarith [hx01.2]⟩)
      rw [heq]; exact ⟨hx, hx01⟩
  rw [hinter, Real.volume_Ioc]; congr 1; field_simp [hM_pos.ne']; ring

/-- Two-dimensional uniform `M × M` grid cell on `UnitAddTorus (Fin 2)`. -/
def torusGridCell (M : ℕ) (idx : Fin (M * M)) : Set (UnitAddTorus (Fin 2)) :=
  let p := finProdFinEquiv.symm idx
  Set.univ.pi fun r : Fin 2 ↦ if r = 0 then torusGridArc M p.1 else torusGridArc M p.2

private theorem nsBoxMeasure_real_torusGridCell {M : ℕ} (hM : 0 < M) (idx : Fin (M * M)) :
    nsBoxMeasure.real (torusGridCell M idx) = (nsPeriod / M) ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hvol : (volume : Measure (UnitAddTorus (Fin 2))) (torusGridCell M idx) =
      ENNReal.ofReal (1 / (M : ℝ) ^ 2) := by
    rw [volume_pi, torusGridCell, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rw [volume_torusGridArc hM, volume_torusGridArc hM, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [Measure.real, nsBoxMeasure_def, periodicBoxMeasure_def, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hvol, ← ENNReal.ofReal_mul (sq_nonneg nsPeriod),
    ENNReal.toReal_ofReal (by positivity)]; ring

/-- Concrete uniform `M × M` cell partition of `[0, 2π]²` (`N_h = M * M`) for any `M > 0`. -/
def uniformTorusGrid (M : ℕ) (hM : 0 < M) : CellPartition2D (M * M) where
  cell := torusGridCell M
  measurableSet_cell _ :=
    MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_torusGridArc M _
  aeDisjoint i j hij := Disjoint.aedisjoint <| Set.disjoint_left.mpr fun z hzi hzj ↦ by
    have hp_ne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      fun h ↦ hij (finProdFinEquiv.symm.injective h)
    rcases not_and_or.mp (mt Prod.ext_iff.mpr hp_ne) with h1 | h2
    · exact Set.disjoint_left.mp (disjoint_torusGridArc h1)
        (by simpa [torusGridCell] using hzi 0 trivial)
        (by simpa [torusGridCell] using hzj 0 trivial)
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      exact Set.disjoint_left.mp (disjoint_torusGridArc h2)
        (by simpa [torusGridCell, h10] using hzi 1 trivial)
        (by simpa [torusGridCell, h10] using hzj 1 trivial)
  ae_mem_iUnion := Eventually.of_forall fun z ↦ by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (by rw [iUnion_torusGridArc hM]; trivial : z 0 ∈ _)
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (by rw [iUnion_torusGridArc hM]; trivial : z 1 ∈ _)
    refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (a, b), fun r _ ↦ ?_⟩
    simp only [Equiv.symm_apply_apply]
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · exact ha
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simpa [h10] using hb
  measure_real_pos idx := by
    rw [nsBoxMeasure_real_torusGridCell hM idx]
    exact sq_pos_of_pos (div_pos nsPeriod_pos (Nat.cast_pos.mpr hM))

/-- Exact cell area `(2π / M)²` for every cell of `uniformTorusGrid M hM`. -/
theorem nsBoxMeasure_real_uniformTorusGrid {M : ℕ} (hM : 0 < M) (idx : Fin (M * M)) :
    nsBoxMeasure.real ((uniformTorusGrid M hM).cell idx) = (nsPeriod / M) ^ 2 :=
  nsBoxMeasure_real_torusGridCell hM idx

/-- Intended-domain non-vacuity witness: on the concrete `2 × 2` periodic grid partition of
`[0, 2π]²` (`N_h = 4`), for every viscosity `ν > 0` there exists a discrete forcing vector
`x ∈ nsDiscreteDomain P (nsForcingBall ν)` whose lifted Leray projection is genuinely nonzero in
`nsSpaceH`. -/
theorem exists_nontrivial_solenoidal_in_nsDiscreteDomain {ν : ℝ} (hν : 0 < ν) :
    let P := uniformTorusGrid 2 two_pos
    ∃ x ∈ nsDiscreteDomain P (nsForcingBall ν),
      lerayProj (cellLiftingVecCLM P x) ≠ 0 := by
  intro P
  let k₁ : Fin 2 → ℤ := ![0, 1]
  let sFun : UnitAddTorus (Fin 2) → ℝ := fun z ↦ (mFourier k₁ z).im
  have hs_cont : Continuous sFun := by dsimp [sFun]; fun_prop
  have hs_mem : MemLp sFun 2 nsBoxMeasure :=
    hs_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  let sLp : Lp ℝ 2 nsBoxMeasure := hs_mem.toLp sFun
  let vVec : L2Vec2D := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then sLp else 0
  have hv0 : vVec.ofLp 0 = sLp := rfl
  have hv1 : vVec.ofLp 1 = 0 := rfl
  have hs_coeff (n : Fin 2 → ℤ) :
      torusCosCoeff (sLp : UnitAddTorus (Fin 2) → ℝ) n = 0 ∧
        (n 0 : ℝ) * torusSinCoeff (sLp : UnitAddTorus (Fin 2) → ℝ) n = 0 := by
    rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff nsPeriod_pos).1 hs_mem.coeFn_toLp),
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff nsPeriod_pos).1 hs_mem.coeFn_toLp)]
    have hsplit (z : UnitAddTorus (Fin 2)) :
        ((sFun z : ℝ) : ℂ) = (-I / 2) * mFourier k₁ z + (I / 2) * mFourier (-k₁) z := by
      have hre : (mFourier (-k₁) z).re = (mFourier k₁ z).re := by rw [mFourier_neg]; simp
      have him : (mFourier (-k₁) z).im = -(mFourier k₁ z).im := by rw [mFourier_neg]; simp
      apply Complex.ext
      · change (mFourier k₁ z).im = _; simp [Complex.mul_re, Complex.add_re, hre, him]; ring
      · simp [Complex.mul_im, Complex.add_im, hre, him]; ring
    have hint : Integrable (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-n) z * ((sFun z : ℝ) : ℂ)) :=
      ((mFourier (-n)).continuous.mul
        (Complex.continuous_ofReal.comp hs_cont)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hint_eq : ∫ z : UnitAddTorus (Fin 2), mFourier (-n) z * ((sFun z : ℝ) : ℂ) =
        (-I / 2) * (if -n + k₁ = 0 then (1 : ℂ) else 0) +
          (I / 2) * (if -n + -k₁ = 0 then (1 : ℂ) else 0) := by
      have hfn : (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-n) z * ((sFun z : ℝ) : ℂ)) =
          fun z ↦ (-I / 2) * mFourier (-n + k₁) z + (I / 2) * mFourier (-n + -k₁) z := by
        funext z; rw [hsplit z, mFourier_add, mFourier_add]; ring
      have hI1 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (-I / 2) * mFourier (-n + k₁) z) :=
        (continuous_const.mul (mFourier (-n + k₁)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hI2 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ (I / 2) * mFourier (-n + -k₁) z) :=
        (continuous_const.mul (mFourier (-n + -k₁)).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [hfn, integral_add hI1 hI2, integral_const_mul, integral_const_mul,
        TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier]
    have hcos_re : torusCosCoeff sFun n =
        (∫ z : UnitAddTorus (Fin 2), mFourier (-n) z * ((sFun z : ℝ) : ℂ)).re := by
      rw [torusCosCoeff_def, show (∫ z, mFourier (-n) z * ((sFun z : ℝ) : ℂ)).re =
          Complex.reCLM (∫ z, mFourier (-n) z * ((sFun z : ℝ) : ℂ)) from rfl,
        ← Complex.reCLM.integral_comp_comm hint]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_re])
    have hsin_im : torusSinCoeff sFun n =
        (∫ z : UnitAddTorus (Fin 2), mFourier (-n) z * ((sFun z : ℝ) : ℂ)).im := by
      rw [torusSinCoeff_def, show (∫ z, mFourier (-n) z * ((sFun z : ℝ) : ℂ)).im =
          Complex.imCLM (∫ z, mFourier (-n) z * ((sFun z : ℝ) : ℂ)) from rfl,
        ← Complex.imCLM.integral_comp_comm hint]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_im])
    refine ⟨by rw [hcos_re, hint_eq]; split_ifs <;> simp, ?_⟩
    by_cases hn0 : n 0 = 0
    · simp [hn0]
    · have h1 : -n + k₁ ≠ 0 := fun h ↦ hn0 (by have h0 := congrFun h 0; simp [k₁] at h0; omega)
      have h2 : -n + -k₁ ≠ 0 := fun h ↦ hn0 (by have h0 := congrFun h 0; simp [k₁] at h0; omega)
      rw [hsin_im, hint_eq]; simp [h1, h2]
  have hv_mem : vVec ∈ nsSpaceH := by
    rw [mem_nsSpaceH_iff, isPeriodicSolenoidalL2_iff]
    refine ⟨fun j ↦ ?_, fun n ↦ ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rw [hv0, isPeriodicZeroMean_iff]; exact (hs_coeff 0).1
      · rw [hv1]; exact isPeriodicZeroMean_zero nsPeriod_pos
    · rw [hv0, hv1, torusCosCoeff_zero_periodic nsPeriod_pos,
        torusSinCoeff_zero_periodic nsPeriod_pos, mul_zero, add_zero, add_zero]
      exact ⟨by rw [(hs_coeff n).1, mul_zero], (hs_coeff n).2⟩
  let vShear : nsSpaceH := ⟨vVec, hv_mem⟩
  let cell00 : Fin 4 := finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))
  let idx0 : Fin (4 * 2) := finProdFinEquiv (cell00, (0 : Fin 2))
  let x₀ : EuclideanSpace ℝ (Fin (4 * 2)) :=
    WithLp.toLp 2 fun r : Fin (4 * 2) ↦ if r = idx0 then (1 : ℝ) else 0
  have hinner_pos : 0 < ⟪lerayProj (cellLiftingVecCLM P x₀), vShear⟫_ℝ := by
    rw [inner_lerayProj_eq, PiLp.inner_apply, Fin.sum_univ_two]
    have hcomp1 : (cellLiftingVecCLM P x₀).ofLp 1 = 0 := by
      rw [cellLiftingVecCLM_ofLp]
      have hz : (WithLp.toLp 2 fun i : Fin 4 ↦ x₀ (finProdFinEquiv (i, 1)) :
          EuclideanSpace ℝ (Fin 4)) = 0 := by
        ext i; simp only [x₀, WithLp.ofLp_zero, Pi.zero_apply, ite_eq_right_iff]
        intro h; have hsnd := congrArg Prod.snd (finProdFinEquiv.injective h); simp at hsnd
      rw [hz, map_zero]
    have hcomp0 : (cellLiftingVecCLM P x₀).ofLp 0 =
        indicatorConstLp 2 (P.measurableSet_cell cell00)
          (measure_ne_top nsBoxMeasure _) (1 : ℝ) := by
      rw [cellLiftingVecCLM_ofLp, cellLiftingScalarCLM_apply, Finset.sum_eq_single cell00]
      · simp [x₀, idx0]
      · intro i _ hi
        have h0 : x₀ (finProdFinEquiv (i, 0)) = 0 := by
          simp only [x₀, idx0, ite_eq_right_iff]
          exact fun h ↦ False.elim (hi (congrArg Prod.fst (finProdFinEquiv.injective h)))
        simp [h0]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    dsimp only [vShear]
    rw [hv0, hv1, hcomp0, hcomp1, inner_zero_right, add_zero,
      L2.inner_indicatorConstLp_one (P.measurableSet_cell cell00)
        (measure_ne_top nsBoxMeasure _) sLp]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    let cell11 : Fin (6 * 6) := finProdFinEquiv ((1 : Fin 6), (1 : Fin 6))
    have hsub_meas := (uniformTorusGrid 6 (by decide)).measurableSet_cell cell11
    let subCell := (uniformTorusGrid 6 (by decide)).cell cell11
    have hsub_subset : subCell ⊆ P.cell cell00 := by
      intro z hz r _
      have hz' : z ∈ torusGridCell 6 cell11 := hz
      simp only [cell11, torusGridCell, Equiv.symm_apply_apply] at hz'
      simp only [cell00, Equiv.symm_apply_apply]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · have h0 := hz' 0 trivial
        simp only [↓reduceIte, torusGridArc, Set.mem_preimage, Set.mem_Ioc, Fin.val_one,
          Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero] at h0 ⊢
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · have h1 := hz' 1 trivial
        simp only [h10, ↓reduceIte, torusGridArc, Set.mem_preimage, Set.mem_Ioc, Fin.val_one,
          Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero] at h1 ⊢
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hs_formula (z : UnitAddTorus (Fin 2)) :
        sFun z = Real.sin (2 * Real.pi * ((AddCircle.measurableEquivIoc 1 0) (z 1)).1) := by
      let y : Fin 2 → ℝ := fun r ↦ ((AddCircle.measurableEquivIoc 1 0) (z r)).1
      have hz_fun : (fun r ↦ ((y r : ℝ) : UnitAddCircle)) = z :=
        funext fun r ↦ (AddCircle.measurableEquivIoc 1 0).symm_apply_apply (z r)
      change (mFourier k₁ z).im = Real.sin (2 * Real.pi * y 1)
      rw [← hz_fun, TauCeti.UnitAddTorus.mFourier_coe_apply]
      have harg : (2 * ↑Real.pi * I * ∑ i : Fin 2, (k₁ i : ℂ) * (y i : ℂ)) =
          ((2 * Real.pi * y 1 : ℝ) : ℂ) * I := by
        rw [Fin.sum_univ_two]
        simp only [k₁, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul,
          Int.cast_one, one_mul, zero_add]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add]
    have hs_nonneg_cell : ∀ z ∈ P.cell cell00, 0 ≤ sFun z := fun z hz ↦ by
      have h1 := hz 1 trivial
      simp only [cell00, Equiv.symm_apply_apply, h10, ↓reduceIte,
        torusGridArc, Set.mem_preimage, Set.mem_Ioc, Fin.val_zero, Nat.cast_zero, zero_div,
        zero_add, Nat.cast_ofNat] at h1
      rw [hs_formula z]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, h1.1])
        (by nlinarith [Real.pi_pos, h1.2])
    have hs_half_sub : ∀ z ∈ subCell, (1 / 2 : ℝ) ≤ sFun z := fun z hz ↦ by
      have h1 := hz 1 trivial
      simp only [cell11, Equiv.symm_apply_apply, h10, ↓reduceIte, torusGridArc, Set.mem_preimage,
        Set.mem_Ioc, Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at h1
      rw [hs_formula z]
      set θ := 2 * Real.pi * ((AddCircle.measurableEquivIoc 1 0) (z 1)).1
      by_cases hmid : θ ≤ Real.pi / 2
      · rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid
          (by dsimp [θ]; nlinarith [Real.pi_pos, h1.1])
      · push Not at hmid; rw [← Real.sin_pi_sub θ, ← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by dsimp [θ]; nlinarith [Real.pi_pos, h1.2])
    rw [integral_congr_ae (ae_restrict_of_ae hs_mem.coeFn_toLp)]
    have hs_int : Integrable sFun nsBoxMeasure := hs_mem.integrable one_le_two
    have hmono1 := setIntegral_mono_set hs_int.integrableOn
      ((ae_restrict_mem (P.measurableSet_cell _)).mono hs_nonneg_cell)
      (Eventually.of_forall fun _ hz ↦ hsub_subset hz)
    have hmono2 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hs_int.integrableOn hsub_meas hs_half_sub
    have hpos_const : 0 < ∫ _z in subCell, (1 / 2 : ℝ) ∂nsBoxMeasure := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos ((uniformTorusGrid 6 (by decide)).measure_real_pos cell11) (by norm_num)
    linarith
  have hp_ne : lerayProj (cellLiftingVecCLM P x₀) ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hinner_pos; exact lt_irrefl 0 hinner_pos
  have hp_norm_pos : 0 < ‖lerayProj (cellLiftingVecCLM P x₀)‖ := norm_pos_iff.mpr hp_ne
  let R : ℝ := nsSmallDataConst * ν ^ 2
  let c : ℝ := R / ‖lerayProj (cellLiftingVecCLM P x₀)‖
  have hc_pos : 0 < c := div_pos (mul_pos nsSmallDataConst_pos (sq_pos_of_pos hν)) hp_norm_pos
  refine ⟨c • x₀, ?_, ?_⟩
  · rw [mem_nsDiscreteDomain_iff, mem_nsForcingBall_iff, map_smul, map_smul, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    exact le_of_eq (div_mul_cancel₀ R hp_norm_pos.ne')
  · rw [map_smul, map_smul]; exact smul_ne_zero hc_pos.ne' hp_ne

end Papers.arxiv_2510_03638
