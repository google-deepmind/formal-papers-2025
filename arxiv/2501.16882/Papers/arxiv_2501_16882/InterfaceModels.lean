module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Poincare.Slab
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Hybrid Spaces and Kirchhoff Plate Interface Model

This module formalizes the concrete hybrid interface spaces and Kirchhoff plate model from
Sections 4.1 and 4.2.1 of Burman, Hansbo, and Larson, *Hybridized Augmented Lagrangian Methods for
Contact Problems* (`arXiv:2501.16882v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_16882.planeStrainLambda`, `Papers.arxiv_2501_16882.planeStrainMu`:
  two-dimensional plane-strain Lamé parameters, positivity bounds, and Hertz benchmark constants.
* `Papers.arxiv_2501_16882.piecewiseConstFun`,
  `Papers.arxiv_2501_16882.piecewiseConstSubmodule`,
  `Papers.arxiv_2501_16882.piecewiseConstProj`: equidistributed piecewise-constant hybrid FE
  space on `(a, b) ⊂ ℝ`, its `L^2` embedding of dimension `N`, cell-average projection, and the
  optimal `O(h_0)` Poincaré–Wirtinger interpolation error bound.
* `Papers.arxiv_2501_16882.plateRigidity`, `Papers.arxiv_2501_16882.plateMomentMat`,
  `Papers.arxiv_2501_16882.plateStrainTensor`, `Papers.arxiv_2501_16882.plateBilinearForm`:
  Kirchhoff plate curvature and moment tensors, Frobenius coercivity and continuity, continuous
  symmetric `H^2(Ω_0)` bilinear form, and strict `H^2_0(Ω_0)` coercivity on bounded planar domains.
  The 16-dimensional Bogner–Fox–Schmit bicubic `Q_3` space is formalized in `BicubicPlate.lean`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 4.1 (2D Hertz benchmark parameters and equidistributed
  piecewise-constant hybrid spaces, lines 650--658):
  `planeStrainLambda`, `planeStrainMu`, `hertzSphereE`, `hertzBlockE`, `piecewiseConstFun`,
  `piecewiseConstSubmodule`, `hertzHybridSpace50`, `hertzHybridSpace100`, `hertzHybridSpace1000`,
  `piecewiseConstProj`, `setIntegral_sq_sub_piecewiseConstProj_le`.
* Section 4.2.1 (eqs. (94)--(96), Kirchhoff plate model,
  lines 709--748):
  `plateDisp3D`, `plateRigidity`, `plateMomentMat`, `plateStrainTensor`,
  `trace_plateStrainTensor_eq_laplacian`, `plateMomentMat_frobenius_coercive`,
  `abs_plateMomentMat_frobenius_le`, `plateBenchmarkRigidity`, `plateBenchmarkDomain`,
  `plateBilinearForm`, `exists_pos_coercive_plateBilinearForm_wkp0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Function MeasureTheory Set TopologicalSpace InnerProductSpace Laplacian
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Plane-strain Lamé parameters and Hertz contact benchmark -/

/-- First Lamé parameter `λ = ν E / ((1 + ν)(1 - 2ν))` under two-dimensional plane strain. -/
@[expose]
def planeStrainLambda (E ν : ℝ) : ℝ := ν * E / ((1 + ν) * (1 - 2 * ν))

/-- Unfolding equation for `planeStrainLambda`. -/
@[simp, grind =]
theorem planeStrainLambda_def (E ν : ℝ) :
    planeStrainLambda E ν = ν * E / ((1 + ν) * (1 - 2 * ν)) := rfl

/-- Second Lamé parameter (shear modulus) `μ = E / (2(1 + ν))` under plane strain. -/
@[expose]
def planeStrainMu (E ν : ℝ) : ℝ := E / (2 * (1 + ν))

/-- Unfolding equation for `planeStrainMu`. -/
@[simp, grind =]
theorem planeStrainMu_def (E ν : ℝ) : planeStrainMu E ν = E / (2 * (1 + ν)) := rfl

/-- Strict positivity of `planeStrainMu` for `0 < E` and `-1 < ν`. -/
theorem planeStrainMu_pos {E ν : ℝ} (hE : 0 < E) (hν : -1 < ν) : 0 < planeStrainMu E ν :=
  div_pos hE (by linarith)

/-- Non-negativity of `planeStrainLambda` for `0 ≤ E` and `0 ≤ ν < 1 / 2`. -/
theorem planeStrainLambda_nonneg {E ν : ℝ} (hE : 0 ≤ E) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1 / 2) :
    0 ≤ planeStrainLambda E ν :=
  div_nonneg (mul_nonneg hν₀ hE) (mul_pos (by linarith) (by linarith)).le

/-- Strict positivity of `planeStrainLambda` for `0 < E` and `0 < ν < 1 / 2`. -/
theorem planeStrainLambda_pos {E ν : ℝ} (hE : 0 < E) (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2) :
    0 < planeStrainLambda E ν :=
  div_pos (mul_pos hν₀ hE) (mul_pos (by linarith) (by linarith))

/-- Strict positivity of `2μ + dλ` for `d : ℕ`, `0 < E`, and `0 ≤ ν < 1 / 2`. -/
theorem planeStrainBulk_pos {E ν : ℝ} (d : ℕ) (hE : 0 < E) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1 / 2) :
    0 < 2 * planeStrainMu E ν + (d : ℝ) * planeStrainLambda E ν := by
  have hmu := planeStrainMu_pos hE (by linarith)
  have hd : 0 ≤ (d : ℝ) * planeStrainLambda E ν :=
    mul_nonneg (Nat.cast_nonneg d) (planeStrainLambda_nonneg hE.le hν₀ hν₁)
  linarith

/-- Two-dimensional plane-strain identity `2μ + 2λ = E / ((1 + ν)(1 - 2ν))`. -/
theorem planeStrain_two_mu_add_two_lambda {E ν : ℝ} (hν₁ : 1 + ν ≠ 0) (hν₂ : 1 - 2 * ν ≠ 0) :
    2 * planeStrainMu E ν + 2 * planeStrainLambda E ν = E / ((1 + ν) * (1 - 2 * ν)) := by
  rw [planeStrainMu_def, planeStrainLambda_def]; field_simp; ring

/-- Hertz benchmark sphere Young's modulus (`E₁ = 2000`). -/
@[expose]
def hertzSphereE : ℝ := 2000
/-- Hertz benchmark sphere Poisson ratio (`ν₁ = 0.3`). -/
@[expose]
def hertzSphereNu : ℝ := 0.3
/-- Hertz benchmark sphere Nitsche parameter (`γ₁ = 10 E₁`). -/
@[expose]
def hertzSphereGamma : ℝ := 10 * hertzSphereE
/-- Hertz benchmark sphere first Lamé parameter. -/
@[expose]
def hertzSphereLambda : ℝ := planeStrainLambda hertzSphereE hertzSphereNu
/-- Hertz benchmark sphere shear modulus. -/
@[expose]
def hertzSphereMu : ℝ := planeStrainMu hertzSphereE hertzSphereNu

/-- Hertz benchmark foundation block Young's modulus (`E₂ = 7000`). -/
@[expose]
def hertzBlockE : ℝ := 7000
/-- Hertz benchmark foundation block Poisson ratio (`ν₂ = 0.3`). -/
@[expose]
def hertzBlockNu : ℝ := 0.3
/-- Hertz benchmark foundation block Nitsche parameter (`γ₂ = 10 E₂`). -/
@[expose]
def hertzBlockGamma : ℝ := 10 * hertzBlockE
/-- Hertz benchmark foundation block first Lamé parameter. -/
@[expose]
def hertzBlockLambda : ℝ := planeStrainLambda hertzBlockE hertzBlockNu
/-- Hertz benchmark foundation block shear modulus. -/
@[expose]
def hertzBlockMu : ℝ := planeStrainMu hertzBlockE hertzBlockNu

/-- Positivity of `hertzSphereLambda`. -/
theorem hertzSphereLambda_pos : 0 < hertzSphereLambda :=
  planeStrainLambda_pos (by norm_num [hertzSphereE]) (by norm_num [hertzSphereNu])
    (by norm_num [hertzSphereNu])

/-- Positivity of `hertzSphereMu`. -/
theorem hertzSphereMu_pos : 0 < hertzSphereMu :=
  planeStrainMu_pos (by norm_num [hertzSphereE]) (by norm_num [hertzSphereNu])

/-- Positivity of `hertzSphereGamma`. -/
theorem hertzSphereGamma_pos : 0 < hertzSphereGamma := by norm_num [hertzSphereGamma, hertzSphereE]

/-- Positivity of `hertzBlockLambda`. -/
theorem hertzBlockLambda_pos : 0 < hertzBlockLambda :=
  planeStrainLambda_pos (by norm_num [hertzBlockE]) (by norm_num [hertzBlockNu])
    (by norm_num [hertzBlockNu])

/-- Positivity of `hertzBlockMu`. -/
theorem hertzBlockMu_pos : 0 < hertzBlockMu :=
  planeStrainMu_pos (by norm_num [hertzBlockE]) (by norm_num [hertzBlockNu])

/-- Positivity of `hertzBlockGamma`. -/
theorem hertzBlockGamma_pos : 0 < hertzBlockGamma := by norm_num [hertzBlockGamma, hertzBlockE]

/-! ### Equidistributed piecewise-constant hybrid finite element space on `(a, b)` -/

/-- Mesh step size `h_0 = (b - a) / N` of an `N`-cell equidistributed partition of `(a, b)`. -/
@[expose]
def piecewiseConstStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / N

/-- Definitional unfolding of `piecewiseConstStep`. -/
@[simp, grind =]
theorem piecewiseConstStep_def (a b : ℝ) (N : ℕ) :
    piecewiseConstStep a b N = (b - a) / N := rfl

/-- Strict positivity of `piecewiseConstStep` when `a < b` and `0 < N`. -/
theorem piecewiseConstStep_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    0 < piecewiseConstStep a b N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- Half-open subinterval `[a + j h_0, a + (j + 1) h_0)` of the `N`-cell partition of `(a, b)`. -/
@[expose]
def piecewiseConstCell (a b : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ico (a + (j : ℝ) * piecewiseConstStep a b N)
    (a + (((j : ℕ) + 1 : ℕ) : ℝ) * piecewiseConstStep a b N)

/-- Definitional unfolding of `piecewiseConstCell`. -/
theorem piecewiseConstCell_def (a b : ℝ) (N : ℕ) (j : Fin N) :
    piecewiseConstCell a b N j =
      Set.Ico (a + (j : ℝ) * piecewiseConstStep a b N)
        (a + (((j : ℕ) + 1 : ℕ) : ℝ) * piecewiseConstStep a b N) := rfl

/-- Measurability of each partition cell `piecewiseConstCell`. -/
theorem measurableSet_piecewiseConstCell (a b : ℝ) (N : ℕ) (j : Fin N) :
    MeasurableSet (piecewiseConstCell a b N j) := measurableSet_Ico

/-- Lebesgue volume of each cell `piecewiseConstCell a b N j`. -/
@[simp, grind =]
theorem volume_piecewiseConstCell (a b : ℝ) (N : ℕ) (j : Fin N) :
    volume (piecewiseConstCell a b N j) = ENNReal.ofReal (piecewiseConstStep a b N) := by
  rw [piecewiseConstCell_def, Real.volume_Ico]; congr 1; push_cast; ring

/-- Real Lebesgue length of `piecewiseConstCell a b N j` when `a ≤ b`. -/
theorem volume_real_piecewiseConstCell {a b : ℝ} (N : ℕ) (j : Fin N) (hab : a ≤ b) :
    volume.real (piecewiseConstCell a b N j) = piecewiseConstStep a b N := by
  have hh : 0 ≤ piecewiseConstStep a b N :=
    div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  rw [Measure.real, volume_piecewiseConstCell a b N j, ENNReal.toReal_ofReal hh]

/-- Distinct cells of the equidistributed partition are pairwise disjoint. -/
theorem pairwise_disjoint_piecewiseConstCell (a b : ℝ) (N : ℕ) :
    Pairwise (Disjoint on piecewiseConstCell a b N) := by
  intro i j hij
  change Disjoint (piecewiseConstCell a b N i) (piecewiseConstCell a b N j)
  rw [Set.disjoint_iff]
  intro x ⟨hxi, hxj⟩
  rw [piecewiseConstCell_def, Set.mem_Ico] at hxi hxj
  have hstep_pos : 0 < piecewiseConstStep a b N := by
    by_contra hle; push Not at hle
    have h1 : a + (((i : ℕ) + 1 : ℕ) : ℝ) * piecewiseConstStep a b N ≤
        a + (i : ℝ) * piecewiseConstStep a b N := by push_cast; linarith
    linarith [hxi.1, hxi.2]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij_lt | hij_eq | hji_lt
  · have hcast : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij_lt
    linarith [hxi.2, hxj.1, mul_le_mul_of_nonneg_right hcast hstep_pos.le]
  · exact hij (Fin.ext hij_eq)
  · have hcast : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji_lt
    linarith [hxj.2, hxi.1, mul_le_mul_of_nonneg_right hcast hstep_pos.le]

/-- Each partition cell `piecewiseConstCell a b N j` is contained in `Set.Ico a b` when `a < b`. -/
theorem piecewiseConstCell_subset_Ico {a b : ℝ} {N : ℕ} (hab : a < b) (j : Fin N) :
    piecewiseConstCell a b N j ⊆ Set.Ico a b := by
  intro x hx
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  have hh := piecewiseConstStep_pos hab hN
  rw [piecewiseConstCell_def, Set.mem_Ico] at hx
  refine ⟨by linarith [hx.1, mul_nonneg (Nat.cast_nonneg (j : ℕ)) hh.le], ?_⟩
  have hN_le : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.is_lt
  have hNh : (N : ℝ) * piecewiseConstStep a b N = b - a := by
    rw [piecewiseConstStep_def]; have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp
  linarith [hx.2, mul_le_mul_of_nonneg_right hN_le hh.le, hNh]

/-- Union of the `N` partition cells covers `Set.Ico a b` when `a < b` and `0 < N`. -/
theorem iUnion_piecewiseConstCell {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    (⋃ j : Fin N, piecewiseConstCell a b N j) = Set.Ico a b := by
  apply Set.Subset.antisymm (Set.iUnion_subset fun j ↦ piecewiseConstCell_subset_Ico hab j)
  intro x hx; rw [Set.mem_Ico] at hx
  have hh := piecewiseConstStep_pos hab hN
  set q := (x - a) / piecewiseConstStep a b N
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hh.le
  have hqN : q < (N : ℝ) := by
    rw [div_lt_iff₀ hh, piecewiseConstStep_def]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    linarith [hx.2, (by field_simp : (N : ℝ) * ((b - a) / (N : ℝ)) = b - a)]
  let k : ℕ := ⌊q⌋₊
  refine Set.mem_iUnion.mpr ⟨⟨k, (Nat.floor_lt hq0).mpr hqN⟩, ?_⟩
  rw [piecewiseConstCell_def, Set.mem_Ico]
  have h1 : (k : ℝ) * piecewiseConstStep a b N ≤ x - a := (le_div_iff₀ hh).mp (Nat.floor_le hq0)
  have h2 : x - a < ((k : ℝ) + 1) * piecewiseConstStep a b N :=
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one q)
  refine ⟨by simpa [k] using (by linarith : a + (k : ℝ) * piecewiseConstStep a b N ≤ x), ?_⟩
  have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  simpa [k, hcast] using (by linarith : x < a + ((k : ℝ) + 1) * piecewiseConstStep a b N)

/-- Piecewise-constant function `∑ j, c_j 1_{I_j}` on the `N`-cell partition of `(a, b)`. -/
@[expose]
def piecewiseConstFun (a b : ℝ) (N : ℕ) (c : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, (piecewiseConstCell a b N j).indicator (fun _ ↦ c j) x

/-- Definitional unfolding of `piecewiseConstFun`. -/
theorem piecewiseConstFun_def (a b : ℝ) (N : ℕ) (c : Fin N → ℝ) (x : ℝ) :
    piecewiseConstFun a b N c x =
      ∑ j : Fin N, (piecewiseConstCell a b N j).indicator (fun _ ↦ c j) x := rfl

/-- Evaluation of `piecewiseConstFun a b N c` inside cell `j`. -/
theorem piecewiseConstFun_apply_of_mem {a b : ℝ} {N : ℕ} (c : Fin N → ℝ) {j : Fin N} {x : ℝ}
    (hx : x ∈ piecewiseConstCell a b N j) : piecewiseConstFun a b N c x = c j := by
  rw [piecewiseConstFun_def, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro i _ hij
    exact Set.indicator_of_notMem
      (Set.disjoint_right.mp (pairwise_disjoint_piecewiseConstCell a b N hij) hx) _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Additivity of `piecewiseConstFun` in the coefficient vector `c`. -/
@[simp, grind =]
theorem piecewiseConstFun_add (a b : ℝ) (N : ℕ) (c₁ c₂ : Fin N → ℝ) :
    piecewiseConstFun a b N (c₁ + c₂) =
      piecewiseConstFun a b N c₁ + piecewiseConstFun a b N c₂ := by
  funext x
  simp only [piecewiseConstFun_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ piecewiseConstCell a b N j <;> simp [hx]

/-- Scalar homogeneity of `piecewiseConstFun` in the coefficient vector `c`. -/
@[simp, grind =]
theorem piecewiseConstFun_smul (a b : ℝ) (N : ℕ) (r : ℝ) (c : Fin N → ℝ) :
    piecewiseConstFun a b N (r • c) = r • piecewiseConstFun a b N c := by
  funext x
  simp only [piecewiseConstFun_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ piecewiseConstCell a b N j <;> simp [hx]

/-- `L^2(a, b)` integrability of `piecewiseConstFun a b N c`. -/
theorem memLp_piecewiseConstFun (a b : ℝ) (N : ℕ) (c : Fin N → ℝ) :
    MemLp (piecewiseConstFun a b N c) 2 (volume.restrict (Set.Ioo a b)) := by
  have hind : ∀ s : Finset (Fin N),
      MemLp (fun x ↦ ∑ j ∈ s, (piecewiseConstCell a b N j).indicator (fun _ ↦ c j) x) 2
        (volume.restrict (Set.Ioo a b)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hjs ih =>
        have hj : MemLp ((piecewiseConstCell a b N j).indicator (fun _ ↦ c j)) 2
            (volume.restrict (Set.Ioo a b)) :=
          MeasureTheory.memLp_indicator_const 2
            (measurableSet_piecewiseConstCell a b N j).nullMeasurableSet (c j)
            (Or.inr (ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _)
              (by rw [volume_piecewiseConstCell]; exact ENNReal.ofReal_lt_top))))
        have hfun : (fun x ↦ ∑ i ∈ Finset.cons j s hjs,
            (piecewiseConstCell a b N i).indicator (fun _ ↦ c i) x) =
            ((piecewiseConstCell a b N j).indicator (fun _ ↦ c j)) +
              (fun x ↦ ∑ i ∈ s, (piecewiseConstCell a b N i).indicator (fun _ ↦ c i) x) := by
          funext x; simp [Finset.sum_insert hjs]
        rw [hfun]; exact hj.add ih
  exact hind Finset.univ

/-- Linear embedding `(Fin N → ℝ) →ₗ[ℝ] L^2(a, b)` of equidistributed piecewise constants. -/
@[expose]
def piecewiseConstToLp (a b : ℝ) (N : ℕ) :
    (Fin N → ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo a b)) where
  toFun c := (memLp_piecewiseConstFun a b N c).toLp (piecewiseConstFun a b N c)
  map_add' c₁ c₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (piecewiseConstFun_add a b N c₁ c₂))
  map_smul' r c := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (piecewiseConstFun_smul a b N r c))

/-- Almost-everywhere representative of `piecewiseConstToLp a b N c` on `(a, b)`. -/
theorem piecewiseConstToLp_coeFn_ae (a b : ℝ) (N : ℕ) (c : Fin N → ℝ) :
    (piecewiseConstToLp a b N c : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)]
      piecewiseConstFun a b N c :=
  (memLp_piecewiseConstFun a b N c).coeFn_toLp

/-- Finite-dimensional submodule `V_{h,0} ⊂ L^2(a, b)` of equidistributed piecewise constants. -/
@[expose]
def piecewiseConstSubmodule (a b : ℝ) (N : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :=
  LinearMap.range (piecewiseConstToLp a b N)

/-- Definitional unfolding of `piecewiseConstSubmodule`. -/
theorem piecewiseConstSubmodule_def (a b : ℝ) (N : ℕ) :
    piecewiseConstSubmodule a b N = LinearMap.range (piecewiseConstToLp a b N) := rfl

/-- Finite-dimensionality of `piecewiseConstSubmodule a b N`. -/
scoped instance instFiniteDimensionalPiecewiseConstSubmodule (a b : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (piecewiseConstSubmodule a b N) := by
  rw [piecewiseConstSubmodule_def]; infer_instance

private theorem setIntegral_Ioo_eq_sum_cells {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ico a b) volume) :
    ∫ x in Set.Ioo a b, f x = ∑ j : Fin N, ∫ x in piecewiseConstCell a b N j, f x := by
  have hae : (Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Ico a b := MeasureTheory.Ioo_ae_eq_Ico
  have hbi : (⋃ j : Fin N, piecewiseConstCell a b N j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin N)), piecewiseConstCell a b N j := by simp
  rw [setIntegral_congr_set hae, ← iUnion_piecewiseConstCell hab hN, hbi,
    MeasureTheory.integral_biUnion_finset Finset.univ
      (fun j _ ↦ measurableSet_piecewiseConstCell a b N j)
      (fun i _ j _ hij ↦ pairwise_disjoint_piecewiseConstCell a b N hij)]
  intro j _; exact hf.mono_set (piecewiseConstCell_subset_Ico hab j)

/-- Exact `L^2(a, b)` inner-product formula for two piecewise-constant functions on `(a, b)`. -/
theorem setIntegral_piecewiseConstFun_mul {a b : ℝ} {N : ℕ} (hab : a < b) (c₁ c₂ : Fin N → ℝ) :
    ∫ x in Set.Ioo a b, piecewiseConstFun a b N c₁ x * piecewiseConstFun a b N c₂ x =
      piecewiseConstStep a b N * ∑ j : Fin N, c₁ j * c₂ j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [piecewiseConstFun]
  have hint : IntegrableOn
      (fun x ↦ piecewiseConstFun a b N c₁ x * piecewiseConstFun a b N c₂ x)
      (Set.Ico a b) volume := by
    have hm1 : Measurable (piecewiseConstFun a b N c₁) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator (measurableSet_piecewiseConstCell a b N j)
    have hm2 : Measurable (piecewiseConstFun a b N c₂) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator (measurableSet_piecewiseConstCell a b N j)
    refine MeasureTheory.IntegrableOn.of_bound
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      (hm1.mul hm2).aestronglyMeasurable ((∑ j : Fin N, |c₁ j|) * (∑ j : Fin N, |c₂ j|)) ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hb : ∀ c : Fin N → ℝ, |piecewiseConstFun a b N c x| ≤ ∑ j : Fin N, |c j| := fun c ↦ by
      rw [piecewiseConstFun_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hx : x ∈ piecewiseConstCell a b N j <;> simp [hx]
    exact mul_le_mul (hb c₁) (hb c₂) (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [setIntegral_Ioo_eq_sum_cells hab hN hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : EqOn (fun x ↦ piecewiseConstFun a b N c₁ x * piecewiseConstFun a b N c₂ x)
      (fun _ ↦ c₁ j * c₂ j) (piecewiseConstCell a b N j) := fun x hx ↦ by
    dsimp only; rw [piecewiseConstFun_apply_of_mem c₁ hx, piecewiseConstFun_apply_of_mem c₂ hx]
  rw [setIntegral_congr_fun (measurableSet_piecewiseConstCell a b N j) hcongr, setIntegral_const,
    volume_real_piecewiseConstCell N j hab.le, smul_eq_mul]

/-- Injectivity of `piecewiseConstToLp a b N` when `a < b`. -/
theorem piecewiseConstToLp_injective {a b : ℝ} (N : ℕ) (hab : a < b) :
    Function.Injective (piecewiseConstToLp a b N) := by
  intro c₁ c₂ h
  have hsub : piecewiseConstToLp a b N (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
  have hae : (fun x ↦ piecewiseConstFun a b N (c₁ - c₂) x *
      piecewiseConstFun a b N (c₁ - c₂) x) =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
    filter_upwards [piecewiseConstToLp_coeFn_ae a b N (c₁ - c₂),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo a b))] with x hx h0
    rw [← hx, hsub, h0, Pi.zero_apply, zero_mul]
  have hint0 : ∫ x in Set.Ioo a b, piecewiseConstFun a b N (c₁ - c₂) x *
      piecewiseConstFun a b N (c₁ - c₂) x = 0 := by rw [integral_congr_ae hae]; simp
  rw [setIntegral_piecewiseConstFun_mul hab] at hint0
  funext j
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  have hh := piecewiseConstStep_pos hab hN
  have hsum0 := (mul_eq_zero.mp hint0).resolve_left hh.ne'
  have hj0 : (c₁ - c₂) j * (c₁ - c₂) j ≤ 0 := by
    rw [← hsum0]
    exact Finset.single_le_sum (fun i _ ↦ mul_self_nonneg ((c₁ - c₂) i)) (Finset.mem_univ j)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm hj0 (mul_self_nonneg _)))

/-- Exact dimension `dim(V_{h,0}) = N` of `piecewiseConstSubmodule a b N` when `a < b`. -/
theorem finrank_piecewiseConstSubmodule {a b : ℝ} (N : ℕ) (hab : a < b) :
    Module.finrank ℝ (piecewiseConstSubmodule a b N) = N := by
  rw [piecewiseConstSubmodule_def,
    LinearMap.finrank_range_of_inj (piecewiseConstToLp_injective N hab),
    Module.finrank_fin_fun]

/-- Benchmark 50-cell piecewise-constant hybrid space on `(-0.4, 0.4)`. -/
abbrev hertzHybridSpace50 : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (-0.4 : ℝ) 0.4))) :=
  piecewiseConstSubmodule (-0.4) 0.4 50
/-- Benchmark 100-cell piecewise-constant hybrid space on `(-0.4, 0.4)`. -/
abbrev hertzHybridSpace100 : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (-0.4 : ℝ) 0.4))) :=
  piecewiseConstSubmodule (-0.4) 0.4 100
/-- Benchmark 1000-cell piecewise-constant hybrid space on `(-0.4, 0.4)`. -/
abbrev hertzHybridSpace1000 : Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (-0.4 : ℝ) 0.4))) :=
  piecewiseConstSubmodule (-0.4) 0.4 1000

/-- Exact dimension `50` of `hertzHybridSpace50`. -/
theorem finrank_hertzHybridSpace50 : Module.finrank ℝ hertzHybridSpace50 = 50 :=
  finrank_piecewiseConstSubmodule 50 (by norm_num)

/-- Exact dimension `100` of `hertzHybridSpace100`. -/
theorem finrank_hertzHybridSpace100 : Module.finrank ℝ hertzHybridSpace100 = 100 :=
  finrank_piecewiseConstSubmodule 100 (by norm_num)

/-- Exact dimension `1000` of `hertzHybridSpace1000`. -/
theorem finrank_hertzHybridSpace1000 : Module.finrank ℝ hertzHybridSpace1000 = 1000 :=
  finrank_piecewiseConstSubmodule 1000 (by norm_num)

/-- Cell-average functional `h_0⁻¹ ∫_{I_j} v` on cell `j` of the `N`-cell partition. -/
@[expose]
def piecewiseConstCellAvg (a b : ℝ) (N : ℕ) (v : ℝ → ℝ) (j : Fin N) : ℝ :=
  (piecewiseConstStep a b N)⁻¹ * ∫ x in piecewiseConstCell a b N j, v x

/-- Cell-average piecewise-constant interpolation operator `π_{h,0}`. -/
@[expose]
def piecewiseConstProj (a b : ℝ) (N : ℕ) (v : ℝ → ℝ) : ℝ → ℝ :=
  piecewiseConstFun a b N (piecewiseConstCellAvg a b N v)

/-- Definitional unfolding of `piecewiseConstProj`. -/
theorem piecewiseConstProj_def (a b : ℝ) (N : ℕ) (v : ℝ → ℝ) :
    piecewiseConstProj a b N v = piecewiseConstFun a b N (piecewiseConstCellAvg a b N v) := rfl

/-- Evaluation of `piecewiseConstProj a b N v` inside cell `j`. -/
theorem piecewiseConstProj_apply_of_mem {a b : ℝ} {N : ℕ} (v : ℝ → ℝ) {j : Fin N} {x : ℝ}
    (hx : x ∈ piecewiseConstCell a b N j) :
    piecewiseConstProj a b N v x =
      (piecewiseConstStep a b N)⁻¹ * ∫ y in piecewiseConstCell a b N j, v y :=
  piecewiseConstFun_apply_of_mem (piecewiseConstCellAvg a b N v) hx

/-- Idempotency of `piecewiseConstProj` on `piecewiseConstFun`. -/
@[simp, grind =]
theorem piecewiseConstProj_piecewiseConstFun {a b : ℝ} {N : ℕ} (hab : a < b) (c : Fin N → ℝ) :
    piecewiseConstProj a b N (piecewiseConstFun a b N c) = piecewiseConstFun a b N c := by
  rw [piecewiseConstProj_def]; congr 1; funext j
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  have hh := piecewiseConstStep_pos hab hN
  rw [piecewiseConstCellAvg]
  have hcongr : EqOn (piecewiseConstFun a b N c) (fun _ ↦ c j) (piecewiseConstCell a b N j) :=
    fun x hx ↦ piecewiseConstFun_apply_of_mem c hx
  rw [setIntegral_congr_fun (measurableSet_piecewiseConstCell a b N j) hcongr, setIntegral_const,
    volume_real_piecewiseConstCell N j hab.le, smul_eq_mul, inv_mul_cancel_left₀ hh.ne']

/-- Membership of the `L^2` class of `piecewiseConstProj` in `piecewiseConstSubmodule`. -/
theorem piecewiseConstProj_toLp_mem_submodule (a b : ℝ) (N : ℕ) (v : ℝ → ℝ) :
    piecewiseConstToLp a b N (piecewiseConstCellAvg a b N v) ∈ piecewiseConstSubmodule a b N :=
  ⟨piecewiseConstCellAvg a b N v, rfl⟩

private theorem setIntegral_abs_sq_le_step_mul_sq {a b : ℝ} {N : ℕ} (hab : a < b) (j : Fin N)
    {f : ℝ → ℝ} (hf : IntegrableOn f (piecewiseConstCell a b N j) volume)
    (hf2 : IntegrableOn (fun t ↦ (f t) ^ 2) (piecewiseConstCell a b N j) volume) :
    (∫ t in piecewiseConstCell a b N j, |f t|) ^ 2 ≤
      piecewiseConstStep a b N * ∫ t in piecewiseConstCell a b N j, (f t) ^ 2 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  have hh := piecewiseConstStep_pos hab hN
  set s := piecewiseConstCell a b N j
  have hs_vol : volume s ≠ ⊤ := by
    dsimp [s]; rw [volume_piecewiseConstCell]; exact ENNReal.ofReal_ne_top
  set M := ∫ t in s, |f t|
  set A := (piecewiseConstStep a b N)⁻¹ * M
  have hA : piecewiseConstStep a b N * A = M := mul_inv_cancel_left₀ hh.ne' M
  have hnonneg : 0 ≤ ∫ t in s, ((f t) ^ 2 - 2 * A * |f t| + A ^ 2) := by
    refine setIntegral_nonneg (measurableSet_piecewiseConstCell a b N j) fun t _ ↦ ?_
    have hsq : 0 ≤ (|f t| - A) ^ 2 := sq_nonneg _
    have hid : (|f t| - A) ^ 2 = (f t) ^ 2 - 2 * A * |f t| + A ^ 2 := by
      calc (|f t| - A) ^ 2 = |f t| ^ 2 - 2 * A * |f t| + A ^ 2 := by ring
        _ = (f t) ^ 2 - 2 * A * |f t| + A ^ 2 := by rw [sq_abs]
    linarith
  have hadd := integral_add (hf2.sub (hf.norm.const_mul (2 * A))) (integrableOn_const hs_vol)
  have hsub := integral_sub hf2 (hf.norm.const_mul (2 * A))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  have hlin : ∫ t in s, ((f t) ^ 2 - 2 * A * |f t| + A ^ 2) =
      (∫ t in s, (f t) ^ 2) - 2 * A * M + piecewiseConstStep a b N * A ^ 2 := by
    have hfabs : IntegrableOn (fun t ↦ 2 * A * |f t|) s volume :=
      (hf.norm.const_mul (2 * A)).congr (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs])
    have hadd1 : ∫ t in s, ((f t) ^ 2 - 2 * A * |f t| + A ^ 2) =
        (∫ t in s, ((f t) ^ 2 - 2 * A * |f t|)) + ∫ _ in s, A ^ 2 :=
      integral_add (hf2.sub hfabs) (integrableOn_const hs_vol)
    have hsub1 : ∫ t in s, ((f t) ^ 2 - 2 * A * |f t|) =
        (∫ t in s, (f t) ^ 2) - ∫ t in s, (2 * A * |f t|) :=
      integral_sub hf2 hfabs
    have hconst_int : ∫ _ in s, A ^ 2 = piecewiseConstStep a b N * A ^ 2 := by
      rw [setIntegral_const, volume_real_piecewiseConstCell N j hab.le, smul_eq_mul]
    rw [hadd1, hsub1, integral_const_mul, hconst_int]
  have halg : -2 * A * M + piecewiseConstStep a b N * A ^ 2 =
      -(piecewiseConstStep a b N * A ^ 2) := by rw [← hA]; ring
  have hbound : piecewiseConstStep a b N * A ^ 2 ≤ ∫ t in s, (f t) ^ 2 := by
    linarith [hnonneg, hlin, halg]
  calc M ^ 2 = (piecewiseConstStep a b N * A) ^ 2 := by rw [hA]
    _ = piecewiseConstStep a b N * (piecewiseConstStep a b N * A ^ 2) := by ring
    _ ≤ piecewiseConstStep a b N * ∫ t in s, (f t) ^ 2 :=
      mul_le_mul_of_nonneg_left hbound hh.le

/-- **Optimal `O(h_0)` cell-average interpolation error bound** on `(a, b)`: for every `C^1`
function `v` on `[a, b]`, `‖v - π_{h,0} v‖_{L^2(a,b)}^2 ≤ h_0^2 ‖v'‖_{L^2(a,b)}^2`. -/
theorem setIntegral_sq_sub_piecewiseConstProj_le {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc a b)) :
    ∫ x in Set.Ioo a b, (v x - piecewiseConstProj a b N v x) ^ 2 ≤
      (piecewiseConstStep a b N) ^ 2 * ∫ x in Set.Ioo a b, (deriv v x) ^ 2 := by
  have hh := piecewiseConstStep_pos hab hN
  have hcont_v : ContinuousOn v (Set.Icc a b) := hv.continuousOn
  have hcont_dw : ContinuousOn (derivWithin v (Set.Icc a b)) (Set.Icc a b) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hae_dw : EqOn (deriv v) (derivWithin v (Set.Icc a b)) (Set.Ioo a b) := fun x hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hint_dw := hcont_dw.integrableOn_compact (μ := volume) isCompact_Icc
  have hint_dw2 := (hcont_dw.pow 2).integrableOn_compact (μ := volume) isCompact_Icc
  have hae_Ioo_Icc : (Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Icc a b := MeasureTheory.Ioo_ae_eq_Icc
  have hint_deriv_Icc : IntegrableOn (deriv v) (Set.Icc a b) volume :=
    ((hint_dw.mono_set Set.Ioo_subset_Icc_self).congr_fun hae_dw.symm
      measurableSet_Ioo).congr_set_ae hae_Ioo_Icc.symm
  have hint_deriv2_Icc : IntegrableOn (fun x ↦ (deriv v x) ^ 2) (Set.Icc a b) volume :=
    ((hint_dw2.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by simp only [Pi.pow_apply, hae_dw hx]) measurableSet_Ioo).congr_set_ae
      hae_Ioo_Icc.symm
  have hint_v_Icc := hcont_v.integrableOn_compact (μ := volume) isCompact_Icc
  have hint_err : IntegrableOn (fun x ↦ (v x - piecewiseConstProj a b N v x) ^ 2)
      (Set.Ico a b) volume := by
    have hm_proj : Measurable (piecewiseConstProj a b N v) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator (measurableSet_piecewiseConstCell a b N j)
    have hmeas_v : AEStronglyMeasurable v (volume.restrict (Set.Ico a b)) :=
      (hcont_v.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_v
    refine MeasureTheory.IntegrableOn.of_bound
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      ((hmeas_v.sub hm_proj.aestronglyMeasurable).pow 2)
      ((|C| + ∑ j : Fin N, |piecewiseConstCellAvg a b N v j|) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hpx : |piecewiseConstProj a b N v x| ≤
        ∑ j : Fin N, |piecewiseConstCellAvg a b N v j| := by
      rw [piecewiseConstProj_def, piecewiseConstFun_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hxj : x ∈ piecewiseConstCell a b N j <;> simp [hxj]
    exact (abs_sub _ _).trans
      (add_le_add ((hC x (Set.Ico_subset_Icc_self hx)).trans (le_abs_self C)) hpx)
  rw [setIntegral_Ioo_eq_sum_cells hab hN hint_err,
    setIntegral_Ioo_eq_sum_cells hab hN (hint_deriv2_Icc.mono_set Set.Ico_subset_Icc_self),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set s := piecewiseConstCell a b N j
  have hs_vol : volume s ≠ ⊤ := by
    dsimp [s]; rw [volume_piecewiseConstCell]; exact ENNReal.ofReal_ne_top
  have hs_sub : s ⊆ Set.Icc a b :=
    (piecewiseConstCell_subset_Ico hab j).trans Set.Ico_subset_Icc_self
  set M := ∫ t in s, |deriv v t|
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg (measurableSet_piecewiseConstCell a b N j)
    fun _ _ ↦ abs_nonneg _
  have hosc : ∀ x ∈ s, ∀ y ∈ s, |v x - v y| ≤ M := by
    have hlt_imp : ∀ y ∈ s, ∀ x ∈ s, y < x → |v x - v y| ≤ M := fun y hy x hx hyx ↦ by
      have huIcc : Set.uIcc y x ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hyx.le]; exact Set.Icc_subset_Icc (hs_sub hy).1 (hs_sub hx).2
      have hftc : ∫ t in y..x, deriv v t = v x - v y := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx.le
          (hcont_v.mono (by rw [← Set.uIcc_of_le hyx.le]; exact huIcc))
          (fun t ht ↦ ?_) ?_
        · have htIoo : t ∈ Set.Ioo a b :=
            ⟨lt_of_le_of_lt (hs_sub hy).1 ht.1, lt_of_lt_of_le ht.2 (hs_sub hx).2⟩
          exact ((hv.contDiffAt (Icc_mem_nhds htIoo.1 htIoo.2)).differentiableAt
            one_ne_zero).hasDerivAt
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyx.le]
          exact hint_deriv_Icc.mono_set (by rw [← Set.uIcc_of_le hyx.le]; exact huIcc)
      have hIoc_sub : Set.Ioc y x ⊆ s := fun t ht ↦ by
        change t ∈ piecewiseConstCell a b N j
        have hx' : x ∈ piecewiseConstCell a b N j := hx
        have hy' : y ∈ piecewiseConstCell a b N j := hy
        rw [piecewiseConstCell_def, Set.mem_Ico] at hx' hy' ⊢
        exact ⟨le_trans hy'.1 ht.1.le, lt_of_le_of_lt ht.2 hx'.2⟩
      rw [← hftc, intervalIntegral.integral_of_le hyx.le]
      calc |∫ t in Set.Ioc y x, deriv v t| ≤ ∫ t in Set.Ioc y x, |deriv v t| := by
            simpa only [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc y x)) (deriv v))
        _ ≤ ∫ t in s, |deriv v t| :=
          setIntegral_mono_set (hint_deriv_Icc.mono_set hs_sub).norm
            (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ hIoc_sub)
    intro x hx y hy
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · exact hlt_imp y hy x hx hyx
    · simpa using hM_nonneg
    · rw [abs_sub_comm]; exact hlt_imp x hx y hy hxy
  have hpt : ∀ x ∈ s, (v x - piecewiseConstProj a b N v x) ^ 2 ≤ M ^ 2 := fun x hx ↦ by
    rw [piecewiseConstProj_apply_of_mem v hx]
    have hint_vs := hint_v_Icc.mono_set hs_sub
    have hint_cx : IntegrableOn (fun _ ↦ v x) s volume := integrableOn_const hs_vol
    have hconst_x : ∫ y in s, v x = piecewiseConstStep a b N * v x := by
      rw [setIntegral_const, volume_real_piecewiseConstCell N j hab.le, smul_eq_mul]
    have hdiff : v x - (piecewiseConstStep a b N)⁻¹ * ∫ y in s, v y =
        (piecewiseConstStep a b N)⁻¹ * ∫ y in s, (v x - v y) := by
      rw [integral_sub hint_cx hint_vs, hconst_x, mul_sub, inv_mul_cancel_left₀ hh.ne']
    have habs_le : |v x - (piecewiseConstStep a b N)⁻¹ * ∫ y in s, v y| ≤ M := by
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have h1 : |∫ y in s, (v x - v y)| ≤ ∫ y in s, |v x - v y| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict s) (fun y ↦ v x - v y))
      have h2 : ∫ y in s, |v x - v y| ≤ ∫ _ in s, M :=
        setIntegral_mono_on (hint_cx.sub hint_vs).norm (integrableOn_const hs_vol)
          (measurableSet_piecewiseConstCell a b N j) (fun y hy ↦ hosc x hx y hy)
      calc (piecewiseConstStep a b N)⁻¹ * |∫ y in s, (v x - v y)| ≤
            (piecewiseConstStep a b N)⁻¹ * ∫ _ in s, M :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hh.le)
        _ = M := by
          rw [setIntegral_const, volume_real_piecewiseConstCell N j hab.le, smul_eq_mul,
            inv_mul_cancel_left₀ hh.ne']
    rw [← sq_abs (v x - _)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  calc ∫ x in s, (v x - piecewiseConstProj a b N v x) ^ 2 ≤ ∫ _ in s, M ^ 2 :=
      setIntegral_mono_on (hint_err.mono_set (piecewiseConstCell_subset_Ico hab j))
        (integrableOn_const hs_vol) (measurableSet_piecewiseConstCell a b N j) hpt
    _ = piecewiseConstStep a b N * M ^ 2 := by
      rw [setIntegral_const, volume_real_piecewiseConstCell N j hab.le, smul_eq_mul]
    _ ≤ piecewiseConstStep a b N * (piecewiseConstStep a b N * ∫ t in s, (deriv v t) ^ 2) :=
      mul_le_mul_of_nonneg_left (setIntegral_abs_sq_le_step_mul_sq hab j
        (hint_deriv_Icc.mono_set hs_sub) (hint_deriv2_Icc.mono_set hs_sub)) hh.le
    _ = (piecewiseConstStep a b N) ^ 2 * ∫ t in s, (deriv v t) ^ 2 := by ring

/-! ### Kirchhoff plate hybrid model and `H^2_0(Ω_0)` coercivity -/

/-- Out-of-plane three-dimensional displacement `(0, 0, u₀(x))` of a Kirchhoff plate. -/
@[expose]
def plateDisp3D (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, u₀ x]

/-- Unfolding equation for `plateDisp3D`. -/
@[simp, grind =]
theorem plateDisp3D_def (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    plateDisp3D u₀ x = WithLp.toLp 2 ![0, 0, u₀ x] := rfl

/-- Flexural rigidity `D = E₀ t³ / (12 (1 + ν₀))` of a Kirchhoff plate of thickness `t`. -/
@[expose]
def plateRigidity (E₀ t ν₀ : ℝ) : ℝ := E₀ * t ^ 3 / (12 * (1 + ν₀))

/-- Unfolding equation for `plateRigidity`. -/
@[simp, grind =]
theorem plateRigidity_def (E₀ t ν₀ : ℝ) :
    plateRigidity E₀ t ν₀ = E₀ * t ^ 3 / (12 * (1 + ν₀)) := rfl

/-- Strict positivity of `plateRigidity` when `0 < E₀`, `0 < t`, and `-1 < ν₀`. -/
theorem plateRigidity_pos {E₀ t ν₀ : ℝ} (hE : 0 < E₀) (ht : 0 < t) (hν : -1 < ν₀) :
    0 < plateRigidity E₀ t ν₀ := div_pos (mul_pos hE (pow_pos ht 3)) (by linarith)

/-- Constitutive bending-moment map `σ_p(H) = D (H + ν₀ (1 - ν₀)⁻¹ (tr H) I)`. -/
@[expose]
def plateMomentMat (D ν₀ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  D • (H + (ν₀ * (1 - ν₀)⁻¹ * Matrix.trace H) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Unfolding equation for `plateMomentMat`. -/
theorem plateMomentMat_def (D ν₀ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    plateMomentMat D ν₀ H =
      D • (H + (ν₀ * (1 - ν₀)⁻¹ * Matrix.trace H) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := rfl

/-- Preservation of matrix symmetry under `plateMomentMat`. -/
theorem plateMomentMat_isSymm (D ν₀ : ℝ) {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    (plateMomentMat D ν₀ H).IsSymm := by
  ext i j; have h01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  fin_cases i <;> fin_cases j <;> simp [plateMomentMat, Matrix.transpose_apply, h01] <;> ring

/-- Classical `2 × 2` plate curvature (Hessian) tensor `(∂_j ∂_i u₀(x))_{i,j}` on `ℝ^2`. -/
@[expose]
def plateStrainTensor (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)

/-- Entrywise evaluation of `plateStrainTensor`. -/
@[simp, grind =]
theorem plateStrainTensor_apply (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    plateStrainTensor u₀ x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := rfl

/-- Symmetry of the classical `2 × 2` plate curvature tensor when `u₀` is `C^2` at `x`. -/
theorem plateStrainTensor_isSymm {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u₀ x) :
    (plateStrainTensor u₀ x).IsSymm := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u₀) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hclm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single i 1)) x =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ u₀) x) := fun i ↦ by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt).comp x hdiff.hasFDerivAt
    simpa [Function.comp_def] using hcomp.fderiv
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [Matrix.transpose_apply, plateStrainTensor_apply, hclm,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Trace of the classical plate curvature tensor equals the Laplacian `Δ u₀ x`. -/
theorem trace_plateStrainTensor_eq_laplacian {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u₀ x) :
    Matrix.trace (plateStrainTensor u₀ x) = Δ u₀ x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u₀) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hclm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single i 1)) x =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ u₀) x) := fun i ↦ by
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt).comp x hdiff.hasFDerivAt
    simpa [Function.comp_def] using hcomp.fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u₀ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Matrix.trace, Matrix.diag_apply, plateStrainTensor_apply, hclm,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]; rfl

/-- Frobenius inner-product symmetry of `plateMomentMat`. -/
theorem plateMomentMat_frobenius_symm (D ν₀ : ℝ) (H₁ H₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, plateMomentMat D ν₀ H₁ i j * H₂ i j) =
      ∑ i : Fin 2, ∑ j : Fin 2, plateMomentMat D ν₀ H₂ i j * H₁ i j := by
  simp only [plateMomentMat, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  norm_num; ring

/-- **Pointwise Frobenius coercivity** of `plateMomentMat` on symmetric `2 × 2` matrices when
`0 < D` and `-1 < ν₀ < 1`, together with strict positivity of the coercivity constant. -/
theorem plateMomentMat_frobenius_coercive {D ν₀ : ℝ} (hD : 0 < D) (hν₁ : -1 < ν₀) (hν₂ : ν₀ < 1)
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    0 < min 1 ((1 + ν₀) / (1 - ν₀)) * D ∧
      min 1 ((1 + ν₀) / (1 - ν₀)) * D * (∑ i : Fin 2, ∑ j : Fin 2, (H i j) ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, plateMomentMat D ν₀ H i j * H i j := by
  have hpos_const : 0 < min 1 ((1 + ν₀) / (1 - ν₀)) * D :=
    mul_pos (lt_min zero_lt_one (div_pos (by linarith) (by linarith))) hD
  refine ⟨hpos_const, ?_⟩
  have h10 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  have hden_ne : 1 - ν₀ ≠ 0 := (by linarith : 0 < 1 - ν₀).ne'
  set c := min 1 ((1 + ν₀) / (1 - ν₀))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ (1 + ν₀) / (1 - ν₀) := min_le_right _ _
  have hid : (∑ i : Fin 2, ∑ j : Fin 2, plateMomentMat D ν₀ H i j * H i j) -
      c * D * (∑ i : Fin 2, ∑ j : Fin 2, (H i j) ^ 2) =
      D * ((1 - c) * ((H 0 0 - H 1 1) ^ 2 / 2 + 2 * (H 0 1) ^ 2) +
        ((1 + ν₀) / (1 - ν₀) - c) * ((H 0 0 + H 1 1) ^ 2 / 2)) := by
    simp only [plateMomentMat, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h10]
    norm_num; field_simp; ring
  have hnonneg : 0 ≤ D * ((1 - c) * ((H 0 0 - H 1 1) ^ 2 / 2 + 2 * (H 0 1) ^ 2) +
      ((1 + ν₀) / (1 - ν₀) - c) * ((H 0 0 + H 1 1) ^ 2 / 2)) :=
    mul_nonneg hD.le (add_nonneg (mul_nonneg (by linarith) (by positivity))
      (mul_nonneg (by linarith) (by positivity)))
  linarith

/-- **Pointwise Frobenius continuity** of `plateMomentMat` on `2 × 2` matrices. -/
theorem abs_plateMomentMat_frobenius_le (D ν₀ : ℝ) (H₁ H₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    |∑ i : Fin 2, ∑ j : Fin 2, plateMomentMat D ν₀ H₁ i j * H₂ i j| ≤
      |D| * (1 + 2 * |ν₀ * (1 - ν₀)⁻¹|) *
        Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (H₁ i j) ^ 2) *
        Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (H₂ i j) ^ 2) := by
  set α := ν₀ * (1 - ν₀)⁻¹
  set n₁ := Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (H₁ i j) ^ 2)
  set n₂ := Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (H₂ i j) ^ 2)
  have hcs12 : |∑ i : Fin 2, ∑ j : Fin 2, H₁ i j * H₂ i j| ≤ n₁ * n₂ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hlag : (∑ i : Fin 2, ∑ j : Fin 2, (H₁ i j) ^ 2) *
        (∑ i : Fin 2, ∑ j : Fin 2, (H₂ i j) ^ 2) -
        (∑ i : Fin 2, ∑ j : Fin 2, H₁ i j * H₂ i j) ^ 2 =
        (H₁ 0 0 * H₂ 0 1 - H₁ 0 1 * H₂ 0 0) ^ 2 +
        (H₁ 0 0 * H₂ 1 0 - H₁ 1 0 * H₂ 0 0) ^ 2 +
        (H₁ 0 0 * H₂ 1 1 - H₁ 1 1 * H₂ 0 0) ^ 2 +
        (H₁ 0 1 * H₂ 1 0 - H₁ 1 0 * H₂ 0 1) ^ 2 +
        (H₁ 0 1 * H₂ 1 1 - H₁ 1 1 * H₂ 0 1) ^ 2 +
        (H₁ 1 0 * H₂ 1 1 - H₁ 1 1 * H₂ 1 0) ^ 2 := by simp only [Fin.sum_univ_two]; ring
    linarith [sq_nonneg (H₁ 0 0 * H₂ 0 1 - H₁ 0 1 * H₂ 0 0),
      sq_nonneg (H₁ 0 0 * H₂ 1 0 - H₁ 1 0 * H₂ 0 0),
      sq_nonneg (H₁ 0 0 * H₂ 1 1 - H₁ 1 1 * H₂ 0 0),
      sq_nonneg (H₁ 0 1 * H₂ 1 0 - H₁ 1 0 * H₂ 0 1),
      sq_nonneg (H₁ 0 1 * H₂ 1 1 - H₁ 1 1 * H₂ 0 1),
      sq_nonneg (H₁ 1 0 * H₂ 1 1 - H₁ 1 1 * H₂ 1 0)]
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      |Matrix.trace M| ≤ Real.sqrt 2 * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) := by
    intro M; rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have htr2 : 2 * (∑ i : Fin 2, ∑ j : Fin 2, (M i j) ^ 2) - (Matrix.trace M) ^ 2 =
        (M 0 0 - M 1 1) ^ 2 + 2 * (M 0 1) ^ 2 + 2 * (M 1 0) ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply]; ring
    linarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1), sq_nonneg (M 1 0)]
  have hdecomp : (∑ i : Fin 2, ∑ j : Fin 2, plateMomentMat D ν₀ H₁ i j * H₂ i j) =
      D * ((∑ i : Fin 2, ∑ j : Fin 2, H₁ i j * H₂ i j) +
        α * Matrix.trace H₁ * Matrix.trace H₂) := by
    simp only [plateMomentMat, α, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]; norm_num; ring
  have htr_prod : |Matrix.trace H₁| * |Matrix.trace H₂| ≤ 2 * n₁ * n₂ := by
    calc |Matrix.trace H₁| * |Matrix.trace H₂|
        ≤ (Real.sqrt 2 * n₁) * (Real.sqrt 2 * n₂) :=
          mul_le_mul (htr H₁) (htr H₂) (abs_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 2) * n₁ * n₂ := by ring
      _ = 2 * n₁ * n₂ := by rw [Real.mul_self_sqrt (by positivity)]
  rw [hdecomp, abs_mul]
  calc |D| * |(∑ i : Fin 2, ∑ j : Fin 2, H₁ i j * H₂ i j) +
          α * Matrix.trace H₁ * Matrix.trace H₂|
      ≤ |D| * (|∑ i : Fin 2, ∑ j : Fin 2, H₁ i j * H₂ i j| +
          |α * Matrix.trace H₁ * Matrix.trace H₂|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg D)
    _ = |D| * (|∑ i : Fin 2, ∑ j : Fin 2, H₁ i j * H₂ i j| +
          |α| * (|Matrix.trace H₁| * |Matrix.trace H₂|)) := by rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ |D| * (n₁ * n₂ + |α| * (2 * n₁ * n₂)) := by gcongr
    _ = |D| * (1 + 2 * |α|) * n₁ * n₂ := by ring

/-- Benchmark Kirchhoff plate flexural rigidity `(E₀, t, ν₀) = (1000, 0.1, 0.5)`. -/
@[expose]
def plateBenchmarkRigidity : ℝ := plateRigidity 1000 0.1 0.5

/-- Exact numerical evaluation `plateBenchmarkRigidity = 1 / 18` and strict positivity. -/
theorem plateBenchmarkRigidity_eq_and_pos :
    plateBenchmarkRigidity = 1 / 18 ∧ 0 < plateBenchmarkRigidity := by
  constructor <;> norm_num [plateBenchmarkRigidity, plateRigidity]

/-- Planar domain `Ω₀ = (-2.5, 2.5) × (-2.5, 2.5) ⊂ ℝ^2` of the Kirchhoff plate benchmark. -/
@[expose]
def plateBenchmarkDomain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | x 0 ∈ Set.Ioo (-2.5 : ℝ) 2.5 ∧ x 1 ∈ Set.Ioo (-2.5 : ℝ) 2.5}
  is_open' :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))

/-- Boundedness of the Kirchhoff plate benchmark domain `plateBenchmarkDomain`. -/
theorem isBounded_plateBenchmarkDomain :
    Bornology.IsBounded (plateBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Metric.isBounded_iff_subset_ball 0]; refine ⟨10, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hx0 : |x 0| < 2.5 := abs_lt.mpr hx.1
  have hx1 : |x 1| < 2.5 := abs_lt.mpr hx.2
  have hsq : ‖x‖ ^ 2 < 10 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs]
    have h0 : |x.ofLp 0| ^ 2 < (2.5 : ℝ) ^ 2 := pow_lt_pow_left₀ hx0 (abs_nonneg _) (by norm_num)
    have h1 : |x.ofLp 1| ^ 2 < (2.5 : ℝ) ^ 2 := pow_lt_pow_left₀ hx1 (abs_nonneg _) (by norm_num)
    linarith [show ((2.5 : ℝ) ^ 2 + (2.5 : ℝ) ^ 2) < (10 : ℝ) ^ 2 by norm_num]
  nlinarith [norm_nonneg x]

/-- Continuous extraction of the `(i, j)` weak second partial derivative entry in `L^2(Ω_0)`. -/
@[expose]
def weakHessianEntryCLM (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))) (i j : Fin 2) :
    TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single i (1 : ℝ)))).compLpL 2
    (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))).comp
    (TauCeti.Wkp.iteratedGradientL 1)

/-- Almost-everywhere representative of `weakHessianEntryCLM Ω₀ i j u` in `L^2(Ω_0)`. -/
theorem weakHessianEntryCLM_coeFn_ae (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 2) (u : TauCeti.Wkp volume Ω₀ 2 2) :
    ∀ᵐ x ∂volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))),
      weakHessianEntryCLM Ω₀ i j u x =
        ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ := by
  dsimp [weakHessianEntryCLM]
  set L : TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin 2)) 1 →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single i (1 : ℝ)))
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
    (p := 2) (μ := volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
    L (TauCeti.Wkp.iteratedGradientL 1 u)] with x hx
  rw [hx]
  change (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))
    (TauCeti.Wkp.iteratedGradientL 1 u x (EuclideanSpace.single i 1)) = _
  rw [innerSL_apply_apply, real_inner_comm, TauCeti.Wkp.iteratedGradientL_apply]

/-- Continuous extraction of the weak Laplacian `tr(D²u)` in `L^2(Ω_0)`. -/
@[expose]
def weakLaplacianCLM (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  weakHessianEntryCLM Ω₀ 0 0 + weakHessianEntryCLM Ω₀ 1 1

/-- Auxiliary bilinear form on `W^{2,2}(Ω_0)` for a single Hessian entry `(i, j)`. -/
@[expose]
def hessianEntryBilinear (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))) (i j : Fin 2) :
    TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ] TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ] ℝ :=
  ((innerSL ℝ (E := Lp ℝ 2
    (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))))).comp
    (weakHessianEntryCLM Ω₀ i j)).flip.comp (weakHessianEntryCLM Ω₀ i j)

private theorem hessianEntryBilinear_apply (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (i j : Fin 2) (u v : TauCeti.Wkp volume Ω₀ 2 2) :
    hessianEntryBilinear Ω₀ i j v u =
      ⟪weakHessianEntryCLM Ω₀ i j u, weakHessianEntryCLM Ω₀ i j v⟫_ℝ := by
  dsimp [hessianEntryBilinear]

/-- Auxiliary bilinear form on `W^{2,2}(Ω_0)` for the weak Laplacian. -/
@[expose]
def laplacianBilinear (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ] TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ] ℝ :=
  ((innerSL ℝ (E := Lp ℝ 2
    (volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))))).comp
    (weakLaplacianCLM Ω₀)).flip.comp (weakLaplacianCLM Ω₀)

private theorem laplacianBilinear_apply (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v : TauCeti.Wkp volume Ω₀ 2 2) :
    laplacianBilinear Ω₀ v u =
      ⟪weakLaplacianCLM Ω₀ u, weakLaplacianCLM Ω₀ v⟫_ℝ := by
  dsimp [laplacianBilinear]

/-- Continuous symmetric `H^2(Ω_0)` bilinear form `a_0(u_0, v) = (σ_p(∇u_0), ε_p(∇v))_{Ω_0}`. -/
@[expose]
def plateBilinearForm (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))) (E₀ t ν₀ : ℝ) :
    TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ] TauCeti.Wkp volume Ω₀ 2 2 →L[ℝ] ℝ :=
  plateRigidity E₀ t ν₀ •
    ((((hessianEntryBilinear Ω₀ 0 0).flip + (hessianEntryBilinear Ω₀ 0 1).flip) +
        ((hessianEntryBilinear Ω₀ 1 0).flip + (hessianEntryBilinear Ω₀ 1 1).flip)) +
      (ν₀ * (1 - ν₀)⁻¹) • (laplacianBilinear Ω₀).flip)

private theorem plateBilinearForm_apply_raw (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (E₀ t ν₀ : ℝ) (u v : TauCeti.Wkp volume Ω₀ 2 2) :
    plateBilinearForm Ω₀ E₀ t ν₀ u v =
      plateRigidity E₀ t ν₀ *
        (((⟪weakHessianEntryCLM Ω₀ 0 0 u, weakHessianEntryCLM Ω₀ 0 0 v⟫_ℝ +
           ⟪weakHessianEntryCLM Ω₀ 0 1 u, weakHessianEntryCLM Ω₀ 0 1 v⟫_ℝ) +
          (⟪weakHessianEntryCLM Ω₀ 1 0 u, weakHessianEntryCLM Ω₀ 1 0 v⟫_ℝ +
           ⟪weakHessianEntryCLM Ω₀ 1 1 u, weakHessianEntryCLM Ω₀ 1 1 v⟫_ℝ)) +
         ν₀ * (1 - ν₀)⁻¹ * ⟪weakLaplacianCLM Ω₀ u, weakLaplacianCLM Ω₀ v⟫_ℝ) := by
  have h1 : plateBilinearForm Ω₀ E₀ t ν₀ u v =
      plateRigidity E₀ t ν₀ *
        (((hessianEntryBilinear Ω₀ 0 0 v u + hessianEntryBilinear Ω₀ 0 1 v u) +
          (hessianEntryBilinear Ω₀ 1 0 v u + hessianEntryBilinear Ω₀ 1 1 v u)) +
         ν₀ * (1 - ν₀)⁻¹ * laplacianBilinear Ω₀ v u) := by
    have h0 : plateBilinearForm Ω₀ E₀ t ν₀ u =
        plateRigidity E₀ t ν₀ •
          ((((hessianEntryBilinear Ω₀ 0 0).flip + (hessianEntryBilinear Ω₀ 0 1).flip) u +
            ((hessianEntryBilinear Ω₀ 1 0).flip + (hessianEntryBilinear Ω₀ 1 1).flip) u) +
           (ν₀ * (1 - ν₀)⁻¹) • (laplacianBilinear Ω₀).flip u) := rfl
    rw [h0]
    rfl
  rw [h1]
  refine congrArg (plateRigidity E₀ t ν₀ * ·) ?_
  refine congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (hessianEntryBilinear_apply Ω₀ 0 0 u v)
        (hessianEntryBilinear_apply Ω₀ 0 1 u v))
      (congrArg₂ (· + ·)
        (hessianEntryBilinear_apply Ω₀ 1 0 u v)
        (hessianEntryBilinear_apply Ω₀ 1 1 u v)))
    (congrArg (ν₀ * (1 - ν₀)⁻¹ * ·) (laplacianBilinear_apply Ω₀ u v))

private theorem plateBilinearForm_integrand_eq (E₀ t ν₀ : ℝ)
    (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) :
    plateRigidity E₀ t ν₀ *
        (((a00 * b00 + a01 * b01) + (a10 * b10 + a11 * b11)) +
         ν₀ * (1 - ν₀)⁻¹ * ((a00 + a11) * (b00 + b11))) =
      (plateRigidity E₀ t ν₀ * (a00 + ν₀ * (1 - ν₀)⁻¹ * (a00 + a11)) * b00 +
       plateRigidity E₀ t ν₀ * a01 * b01) +
      (plateRigidity E₀ t ν₀ * a10 * b10 +
       plateRigidity E₀ t ν₀ * (a11 + ν₀ * (1 - ν₀)⁻¹ * (a00 + a11)) * b11) := by
  ring

private def mat2x2 (m00 m01 m10 m11 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then m00 else m01) else (if j = 0 then m10 else m11)

private theorem plateBilinearForm_sum_eq_four (D ν₀ : ℝ)
    (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      plateMomentMat D ν₀ (mat2x2 a00 a01 a10 a11) i j *
        mat2x2 b00 b01 b10 b11 i j) =
      (D * (a00 + ν₀ * (1 - ν₀)⁻¹ * (a00 + a11)) * b00 + D * a01 * b01) +
      (D * a10 * b10 + D * (a11 + ν₀ * (1 - ν₀)⁻¹ * (a00 + a11)) * b11) := by
  simp only [Fin.sum_univ_two, plateMomentMat, mat2x2, Matrix.trace, Matrix.diag_apply,
    Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  norm_num

/-- Integral curvature–moment representation of `plateBilinearForm` over `Ω₀`. -/
theorem plateBilinearForm_eq_integral (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (E₀ t ν₀ : ℝ) (u v : TauCeti.Wkp volume Ω₀ 2 2) :
    plateBilinearForm Ω₀ E₀ t ν₀ u v =
      ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))),
        ∑ i : Fin 2, ∑ j : Fin 2,
          plateMomentMat (plateRigidity E₀ t ν₀) ν₀
            (Matrix.of fun r s ↦
              ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single r 1),
                EuclideanSpace.single s 1⟫_ℝ) i j *
            ⟪TauCeti.Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ := by
  set μ := volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))
  let g00 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 0 0 u x
  let g01 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 0 1 u x
  let g10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 1 0 u x
  let g11 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 1 1 u x
  let h00 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 0 0 v x
  let h01 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 0 1 v x
  let h10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 1 0 v x
  let h11 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakHessianEntryCLM Ω₀ 1 1 v x
  let gu : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakLaplacianCLM Ω₀ u x
  let gv : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ weakLaplacianCLM Ω₀ v x
  have hterm : ∀ i j : Fin 2,
      ⟪weakHessianEntryCLM Ω₀ i j u, weakHessianEntryCLM Ω₀ i j v⟫_ℝ =
        ∫ x, weakHessianEntryCLM Ω₀ i j u x * weakHessianEntryCLM Ω₀ i j v x ∂μ := fun i j ↦ by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hlap_term : ⟪weakLaplacianCLM Ω₀ u, weakLaplacianCLM Ω₀ v⟫_ℝ =
      ∫ x, gu x * gv x ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hint_ij : ∀ i j : Fin 2,
      Integrable (fun x ↦ weakHessianEntryCLM Ω₀ i j u x * weakHessianEntryCLM Ω₀ i j v x) μ :=
    fun i j ↦ (L2.integrable_inner (𝕜 := ℝ)
      (weakHessianEntryCLM Ω₀ i j u) (weakHessianEntryCLM Ω₀ i j v)).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
  have hint_lap : Integrable (fun x ↦ gu x * gv x) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (weakLaplacianCLM Ω₀ u) (weakLaplacianCLM Ω₀ v)).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
  have hint01 : Integrable (fun x ↦ g00 x * h00 x + g01 x * h01 x) μ :=
    (hint_ij 0 0).add (hint_ij 0 1)
  have hint10 : Integrable (fun x ↦ g10 x * h10 x + g11 x * h11 x) μ :=
    (hint_ij 1 0).add (hint_ij 1 1)
  have hint03 : Integrable (fun x ↦
      (g00 x * h00 x + g01 x * h01 x) + (g10 x * h10 x + g11 x * h11 x)) μ :=
    hint01.add hint10
  have hint_mul_lap : Integrable (fun x ↦ ν₀ * (1 - ν₀)⁻¹ * (gu x * gv x)) μ :=
    hint_lap.const_mul (ν₀ * (1 - ν₀)⁻¹)
  have hcomb :
      plateRigidity E₀ t ν₀ *
        (((∫ x, g00 x * h00 x ∂μ) + (∫ x, g01 x * h01 x ∂μ)) +
         ((∫ x, g10 x * h10 x ∂μ) + (∫ x, g11 x * h11 x ∂μ)) +
         ν₀ * (1 - ν₀)⁻¹ * ∫ x, gu x * gv x ∂μ) =
      ∫ x, plateRigidity E₀ t ν₀ *
        (((g00 x * h00 x + g01 x * h01 x) + (g10 x * h10 x + g11 x * h11 x)) +
         ν₀ * (1 - ν₀)⁻¹ * (gu x * gv x)) ∂μ := by
    rw [← integral_add (hint_ij 0 0) (hint_ij 0 1),
      ← integral_add (hint_ij 1 0) (hint_ij 1 1),
      ← integral_add hint01 hint10,
      ← integral_const_mul (ν₀ * (1 - ν₀)⁻¹) (fun x ↦ gu x * gv x),
      ← integral_add hint03 hint_mul_lap,
      ← integral_const_mul (plateRigidity E₀ t ν₀)]
  rw [plateBilinearForm_apply_raw, hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1, hlap_term, hcomb]
  have hu_ae := weakHessianEntryCLM_coeFn_ae Ω₀
  have hulap : ∀ᵐ x ∂μ, gu x = g00 x + g11 x :=
    Lp.coeFn_add (weakHessianEntryCLM Ω₀ 0 0 u) (weakHessianEntryCLM Ω₀ 1 1 u)
  have hvlap : ∀ᵐ x ∂μ, gv x = h00 x + h11 x :=
    Lp.coeFn_add (weakHessianEntryCLM Ω₀ 0 0 v) (weakHessianEntryCLM Ω₀ 1 1 v)
  refine integral_congr_ae ?_
  filter_upwards [hu_ae 0 0 u, hu_ae 0 1 u, hu_ae 1 0 u, hu_ae 1 1 u,
    hu_ae 0 0 v, hu_ae 0 1 v, hu_ae 1 0 v, hu_ae 1 1 v, hulap, hvlap] with x
    hu00 hu01 hu10 hu11 hv00 hv01 hv10 hv11 hul hvl
  have hmatU : (Matrix.of fun r s ↦
      ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single r 1),
        EuclideanSpace.single s 1⟫_ℝ) = mat2x2 (g00 x) (g01 x) (g10 x) (g11 x) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [mat2x2, g00, g01, g10, g11, hu00, hu01, hu10, hu11]
  have hmatV : ∀ i j : Fin 2,
      ⟪TauCeti.Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = mat2x2 (h00 x) (h01 x) (h10 x) (h11 x) i j :=
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [mat2x2, h00, h01, h10, h11, hv00, hv01, hv10, hv11]
  have hrhs : (∑ i : Fin 2, ∑ j : Fin 2,
      plateMomentMat (plateRigidity E₀ t ν₀) ν₀
        (Matrix.of fun r s ↦
          ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single r 1),
            EuclideanSpace.single s 1⟫_ℝ) i j *
        ⟪TauCeti.Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ) =
      (plateRigidity E₀ t ν₀ * (g00 x + ν₀ * (1 - ν₀)⁻¹ * (g00 x + g11 x)) * h00 x +
       plateRigidity E₀ t ν₀ * g01 x * h01 x) +
      (plateRigidity E₀ t ν₀ * g10 x * h10 x +
       plateRigidity E₀ t ν₀ * (g11 x + ν₀ * (1 - ν₀)⁻¹ * (g00 x + g11 x)) * h11 x) := by
    simp_rw [hmatU, hmatV]
    exact plateBilinearForm_sum_eq_four (plateRigidity E₀ t ν₀) ν₀
      (g00 x) (g01 x) (g10 x) (g11 x) (h00 x) (h01 x) (h10 x) (h11 x)
  rw [hul, hvl, hrhs]
  exact plateBilinearForm_integrand_eq E₀ t ν₀
    (g00 x) (g01 x) (g10 x) (g11 x) (h00 x) (h01 x) (h10 x) (h11 x)

/-- Symmetry of the Kirchhoff plate bilinear form `plateBilinearForm`. -/
theorem plateBilinearForm_symm (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (E₀ t ν₀ : ℝ) (u v : TauCeti.Wkp volume Ω₀ 2 2) :
    plateBilinearForm Ω₀ E₀ t ν₀ u v = plateBilinearForm Ω₀ E₀ t ν₀ v u := by
  rw [plateBilinearForm_eq_integral, plateBilinearForm_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact plateMomentMat_frobenius_symm (plateRigidity E₀ t ν₀) ν₀ _ _

/-- Continuity bound for `plateBilinearForm` in the `W^{2,2}(Ω₀)` norm. -/
theorem abs_plateBilinearForm_le (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)))
    (E₀ t ν₀ : ℝ) (u v : TauCeti.Wkp volume Ω₀ 2 2) :
    |plateBilinearForm Ω₀ E₀ t ν₀ u v| ≤ ‖plateBilinearForm Ω₀ E₀ t ν₀‖ * ‖u‖ * ‖v‖ := by
  simpa only [Real.norm_eq_abs, mul_assoc] using (plateBilinearForm Ω₀ E₀ t ν₀).le_opNorm₂ u v

private theorem opNorm_sq_le_frobenius_planar (A : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
  set F := ∑ i : Fin 2, ∑ j : Fin 2,
    ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ‖A‖ ≤ Real.sqrt F := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg F) fun w ↦ ?_
    have hw_eq : w = w 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        w 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext k; fin_cases k <;> simp
    have hAw : A w = w 0 • A (EuclideanSpace.single 0 1) +
        w 1 • A (EuclideanSpace.single 1 1) := by
      conv_lhs => rw [hw_eq]; rw [map_add, map_smul, map_smul]
    have hparseval : ∀ v : EuclideanSpace ℝ (Fin 2),
        ‖v‖ ^ 2 = ⟪v, EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
          ⟪v, EuclideanSpace.single 1 1⟫_ℝ ^ 2 := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
    have hsq : ‖A w‖ ^ 2 ≤ F * ‖w‖ ^ 2 := by
      rw [hparseval (A w), EuclideanSpace.norm_sq_eq]
      simp only [hAw, Fin.sum_univ_two, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        Real.norm_eq_abs, sq_abs, F]
      linarith [
        sq_nonneg (w 0 * ⟪A (EuclideanSpace.single 1 1), EuclideanSpace.single 0 1⟫_ℝ -
          w 1 * ⟪A (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ),
        sq_nonneg (w 0 * ⟪A (EuclideanSpace.single 1 1), EuclideanSpace.single 1 1⟫_ℝ -
          w 1 * ⟪A (EuclideanSpace.single 0 1), EuclideanSpace.single 1 1⟫_ℝ)]
    calc ‖A w‖ = Real.sqrt (‖A w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (F * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt F * ‖w‖ := by rw [Real.sqrt_mul hF0, Real.sqrt_sq (norm_nonneg _)]
  calc ‖A‖ ^ 2 ≤ (Real.sqrt F) ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hbound 2
    _ = F := Real.sq_sqrt hF0

private theorem norm_iteratedGradient_one_sq_le_sum_entries
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))) (u : TauCeti.Wkp volume Ω₀ 2 2) :
    ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪TauCeti.Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ ^ 2 := by
  set μ := volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))
  set H := TauCeti.Wkp.iteratedGradient 1 u
  have hH_norm_sq : ‖H‖ ^ 2 = ∫ x, ‖H x‖ ^ 2 ∂μ := by
    have hint_sq : Integrable (fun x ↦ ‖H x‖ ^ 2) μ := (Lp.memLp H).norm.integrable_sq
    rw [Lp.norm_def, ← ENNReal.toReal_pow,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable H)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hrpow : ((∫⁻ x, ‖H x‖ₑ ^ (2 : ℝ) ∂μ) ^ (2⁻¹ : ℝ)) ^ (2 : ℕ) =
        ∫⁻ x, ‖H x‖ₑ ^ (2 : ℝ) ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [hrpow, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg (H x))]
  have hint_H2 : Integrable (fun x ↦ ‖H x‖ ^ 2) μ := (Lp.memLp H).norm.integrable_sq
  have hint_ij : ∀ i j : Fin 2, Integrable (fun x ↦
      ⟪H x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2) μ := fun i j ↦ by
    refine (L2.integrable_inner (𝕜 := ℝ) (weakHessianEntryCLM Ω₀ i j u)
      (weakHessianEntryCLM Ω₀ i j u)).congr ?_
    filter_upwards [weakHessianEntryCLM_coeFn_ae Ω₀ i j u] with x hx
    change weakHessianEntryCLM Ω₀ i j u x * weakHessianEntryCLM Ω₀ i j u x =
      ⟪H x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2
    rw [hx, sq]
  have hint_sum := ((hint_ij 0 0).add (hint_ij 0 1)).add ((hint_ij 1 0).add (hint_ij 1 1))
  rw [hH_norm_sq]
  calc ∫ x, ‖H x‖ ^ 2 ∂μ
      ≤ ∫ x, (⟪H x (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
          ⟪H x (EuclideanSpace.single 0 1), EuclideanSpace.single 1 1⟫_ℝ ^ 2 +
         (⟪H x (EuclideanSpace.single 1 1), EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
          ⟪H x (EuclideanSpace.single 1 1), EuclideanSpace.single 1 1⟫_ℝ ^ 2)) ∂μ := by
        refine integral_mono hint_H2 hint_sum fun x ↦ ?_
        simpa [Fin.sum_univ_two, add_assoc] using opNorm_sq_le_frobenius_planar (H x)
    _ = ∑ i : Fin 2, ∑ j : Fin 2,
          ∫ x, ⟪H x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ ^ 2 ∂μ := by
        have ha1 := integral_add ((hint_ij 0 0).add (hint_ij 0 1)) ((hint_ij 1 0).add (hint_ij 1 1))
        have ha2 := integral_add (hint_ij 0 0) (hint_ij 0 1)
        have ha3 := integral_add (hint_ij 1 0) (hint_ij 1 1)
        dsimp only [Pi.add_apply] at ha1 ha2 ha3
        simp only [Fin.sum_univ_two]
        linarith [ha1, ha2, ha3]

private theorem poincare_wkp0_two_of_subset_ball {Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball c R)
    (u : TauCeti.Wkp0 volume Ω₀ 2 2) :
    ‖(u : TauCeti.Wkp volume Ω₀ 2 2)‖ ^ 2 ≤
      (1 + 4 * R ^ 2 + 16 * R ^ 4) *
        ‖TauCeti.Wkp.iteratedGradient 1 (u : TauCeti.Wkp volume Ω₀ 2 2)‖ ^ 2 := by
  have hclosed : IsClosed {w : TauCeti.Wkp volume Ω₀ 2 2 |
      ‖w‖ ^ 2 ≤ (1 + 4 * R ^ 2 + 16 * R ^ 4) * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2} := by
    have hcont : Continuous (fun w : TauCeti.Wkp volume Ω₀ 2 2 ↦
        ‖TauCeti.Wkp.iteratedGradient 1 w‖) := by
      have hL : (fun w : TauCeti.Wkp volume Ω₀ 2 2 ↦
          ‖TauCeti.Wkp.iteratedGradient 1 w‖) =
          fun w ↦ ‖TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 1 w‖ :=
        funext fun w ↦ by rw [TauCeti.Wkp.iteratedGradientL_apply]
      rw [hL]
      exact (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Ω₀) (p := 2) 1).continuous.norm
    exact isClosed_le (continuous_norm.pow 2) ((hcont.pow 2).const_mul _)
  refine TauCeti.wkp0Submodule_subset_of_isClosed 2 hclosed (fun phi ↦ ?_) u.2
  set w := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω₀) (p := 2) 2 phi
  change ‖w‖ ^ 2 ≤ (1 + 4 * R ^ 2 + 16 * R ^ 4) * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2
  have hnorm_decomp : ‖w‖ ^ 2 =
      ‖TauCeti.Wkp.value 2 w‖ ^ 2 +
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ ^ 2 +
        ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 := by
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w,
      TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
        (TauCeti.Wkp.lowerOrder 1 w),
      TauCeti.Wkp.value_succ 1 w, TauCeti.Wkp.value_succ 0 (TauCeti.Wkp.lowerOrder 1 w),
      TauCeti.Wkp.value_zero]
  have hsupp_phi : Function.support (phi : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball c R :=
    (subset_tsupport _).trans (phi.tsupport_subset.trans hΩ)
  have hsupp_grad : Function.support (gradient (phi : EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆
      Metric.ball c R := by
    rw [← TauCeti.iteratedGradientChain_zero]
    exact (subset_tsupport _).trans ((TauCeti.tsupport_iteratedGradientChain_subset _ 0).trans
      (phi.tsupport_subset.trans hΩ))
  have hgrad_smooth : ContDiff ℝ 1 (gradient (phi : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
    rw [← TauCeti.iteratedGradientChain_zero]
    exact contDiff_iff_contDiffAt.mpr fun _ ↦
      TauCeti.contDiffAt_iteratedGradientChain phi.contDiff.contDiffAt 0 (by simp)
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_val := TauCeti.eLpNorm_le_eLpNorm_fderiv_of_support_subset_ball
    (phi.contDiff.of_le (by simp)) hsupp_phi hp1
  have hp_grad := TauCeti.eLpNorm_le_eLpNorm_fderiv_of_support_subset_slab (i := (0 : Fin 2))
    (a := c 0 - R) (b := c 0 + R) hgrad_smooth
    (fun x hx ↦ by
      rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall]
      exact (PiLp.dist_apply_le x c 0).trans (Metric.mem_ball.1 (hsupp_grad hx)).le) hp1
  rw [show (c 0 + R) - (c 0 - R) = 2 * R by ring] at hp_grad
  have hn_val : ‖TauCeti.Wkp.value 2 w‖ =
      (eLpNorm (phi : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume).toReal := by
    rw [Lp.norm_def, ← Lp.eNorm_def, TauCeti.Wkp.enorm_value_ofTestFunctionₗ]
  have hn_grad : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ =
      (eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume).toReal := by
    rw [TauCeti.Wkp.lowerOrder_ofTestFunctionₗ, Lp.norm_def, ← Lp.eNorm_def,
      TauCeti.Wkp.enorm_iteratedGradient_ofTestFunctionₗ]
    congr 1
    exact eLpNorm_congr_norm_ae
      ((phi.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
      ((phi.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ norm_iteratedFDeriv_one (phi : EuclideanSpace ℝ (Fin 2) → ℝ))
  have heq_grad_fderiv : eLpNorm (gradient (phi : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume =
      eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume :=
    eLpNorm_congr_norm_ae hgrad_smooth.continuous.aestronglyMeasurable
      ((phi.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by simp [gradient])
  have hn_hess : ‖TauCeti.Wkp.iteratedGradient 1 w‖ =
      (eLpNorm (fderiv ℝ (gradient (phi : EuclideanSpace ℝ (Fin 2) → ℝ))) 2 volume).toReal := by
    rw [Lp.norm_def, ← Lp.eNorm_def, TauCeti.Wkp.enorm_iteratedGradient_ofTestFunctionₗ]
    congr 1
    refine eLpNorm_congr_norm_ae
      ((phi.contDiff.continuous_iteratedFDeriv (m := 2) (by simp)).aestronglyMeasurable)
      ((hgrad_smooth.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hch := TauCeti.norm_iteratedGradientChain (phi : EuclideanSpace ℝ (Fin 2) → ℝ) 1 x
    simpa [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero] using hch.symm
  have hfin_hess : eLpNorm (fderiv ℝ (gradient (phi : EuclideanSpace ℝ (Fin 2) → ℝ))) 2 volume ≠
      ⊤ :=
    ((hgrad_smooth.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (by
        rw [← TauCeti.iteratedGradientChain_zero]
        exact ((TauCeti.hasCompactSupport_iteratedGradientChain
          phi.hasCompactSupport 0).fderiv ℝ))).ne
  have hfin_grad : eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume ≠ ⊤ :=
    ((phi.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (phi.hasCompactSupport.fderiv ℝ)).ne
  have hle_grad : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ ≤
      2 * R * ‖TauCeti.Wkp.iteratedGradient 1 w‖ := by
    rw [hn_grad, hn_hess, ← ENNReal.toReal_ofReal (mul_nonneg zero_le_two hR),
      ← ENNReal.toReal_mul, ← heq_grad_fderiv]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_hess) hp_grad
  have hle_val : ‖TauCeti.Wkp.value 2 w‖ ≤
      2 * R * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ := by
    rw [hn_val, hn_grad, ← ENNReal.toReal_ofReal (mul_nonneg zero_le_two hR), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_grad) hp_val
  have hsq_grad : ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ ^ 2 ≤
      4 * R ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hle_grad 2
    linarith [show (2 * R * ‖TauCeti.Wkp.iteratedGradient 1 w‖) ^ 2 =
      4 * R ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 by ring]
  have hsq_val : ‖TauCeti.Wkp.value 2 w‖ ^ 2 ≤
      16 * R ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hle_val 2
    calc ‖TauCeti.Wkp.value 2 w‖ ^ 2
        ≤ 4 * R ^ 2 * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ ^ 2 := by
          linarith [show (2 * R * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖) ^
            2 = 4 * R ^ 2 * ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)‖ ^ 2 by
            ring]
      _ ≤ 4 * R ^ 2 * (4 * R ^ 2 * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_grad (by positivity)
      _ = 16 * R ^ 4 * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 := by ring
  linarith [hnorm_decomp, hsq_grad, hsq_val]

/-- **Strict `H^2_0(Ω_0)` coercivity** of `plateBilinearForm` on any bounded open planar domain
`Ω₀ ⊂ ℝ^2` when `0 < E₀`, `0 < t`, and `-1 < ν₀ < 1`. -/
theorem exists_pos_coercive_plateBilinearForm_wkp0
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
    {E₀ t ν₀ : ℝ} (hE : 0 < E₀) (ht : 0 < t) (hν₁ : -1 < ν₀) (hν₂ : ν₀ < 1) :
    ∃ c > 0, ∀ u : TauCeti.Wkp0 volume Ω₀ 2 2,
      c * ‖(u : TauCeti.Wkp volume Ω₀ 2 2)‖ ^ 2 ≤
        plateBilinearForm Ω₀ E₀ t ν₀ u u := by
  obtain ⟨r, hr0, hball⟩ := hΩ.subset_ball_lt 0 (0 : EuclideanSpace ℝ (Fin 2))
  have hD := plateRigidity_pos hE ht hν₁
  set α := min 1 ((1 + ν₀) / (1 - ν₀)) * plateRigidity E₀ t ν₀
  have hα : 0 < α := mul_pos (lt_min zero_lt_one (div_pos (by linarith) (by linarith))) hD
  set P := 1 + 4 * r ^ 2 + 16 * r ^ 4
  have hP : 0 < P := by positivity
  refine ⟨α / P, div_pos hα hP, fun u ↦ ?_⟩
  set w : TauCeti.Wkp volume Ω₀ 2 2 := (u : TauCeti.Wkp volume Ω₀ 2 2)
  set μ := volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))
  have hsymm_ae : ∀ᵐ x ∂μ, (Matrix.of fun i j : Fin 2 ↦
      ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ).IsSymm := by
    filter_upwards [TauCeti.Wkp.inner_iteratedGradient_one_apply_ae_eq w
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)] with x hx
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, hx]
  have hint_ij : ∀ i j : Fin 2, Integrable (fun x ↦
      ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ ^ 2) μ := fun i j ↦ by
    refine (L2.integrable_inner (𝕜 := ℝ) (weakHessianEntryCLM Ω₀ i j w)
      (weakHessianEntryCLM Ω₀ i j w)).congr ?_
    filter_upwards [weakHessianEntryCLM_coeFn_ae Ω₀ i j w] with x hx
    change weakHessianEntryCLM Ω₀ i j w x * weakHessianEntryCLM Ω₀ i j w x =
      ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ ^ 2
    rw [hx, sq]
  have hint_sum_ij : Integrable (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ ^ 2) μ := by
    refine (((hint_ij 0 0).add (hint_ij 0 1)).add ((hint_ij 1 0).add (hint_ij 1 1))).congr
      (ae_of_all _ fun x ↦ by simp [Fin.sum_univ_two, add_assoc])
  have hint_rhs : Integrable (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      plateMomentMat (plateRigidity E₀ t ν₀) ν₀
        (Matrix.of fun r s ↦
          ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single r 1),
            EuclideanSpace.single s 1⟫_ℝ) i j *
        ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ) μ := by
    have hlap_int : Integrable (fun x ↦ (weakLaplacianCLM Ω₀ w x) ^ 2) μ := by
      simpa [sq] using L2.integrable_inner (𝕜 := ℝ) (weakLaplacianCLM Ω₀ w) (weakLaplacianCLM Ω₀ w)
    refine ((hint_sum_ij.add (hlap_int.const_mul (ν₀ * (1 - ν₀)⁻¹))).const_mul
      (plateRigidity E₀ t ν₀)).congr ?_
    filter_upwards [weakHessianEntryCLM_coeFn_ae Ω₀ 0 0 w, weakHessianEntryCLM_coeFn_ae Ω₀ 0 1 w,
      weakHessianEntryCLM_coeFn_ae Ω₀ 1 0 w, weakHessianEntryCLM_coeFn_ae Ω₀ 1 1 w,
      Lp.coeFn_add (weakHessianEntryCLM Ω₀ 0 0 w) (weakHessianEntryCLM Ω₀ 1 1 w)] with x
      h00 h01 h10 h11 hlap
    have hlap' : weakLaplacianCLM Ω₀ w x =
        weakHessianEntryCLM Ω₀ 0 0 w x + weakHessianEntryCLM Ω₀ 1 1 w x := hlap
    have hlhs : plateRigidity E₀ t ν₀ *
        (((fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
            ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ ^ 2) +
          fun x ↦ ν₀ * (1 - ν₀)⁻¹ * (weakLaplacianCLM Ω₀ w x) ^ 2) x) =
        plateRigidity E₀ t ν₀ *
          (((⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single 0 1),
              EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
             ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single 0 1),
              EuclideanSpace.single 1 1⟫_ℝ ^ 2) +
            (⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single 1 1),
              EuclideanSpace.single 0 1⟫_ℝ ^ 2 +
             ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single 1 1),
              EuclideanSpace.single 1 1⟫_ℝ ^ 2)) +
           ν₀ * (1 - ν₀)⁻¹ *
             (⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single 0 1),
                EuclideanSpace.single 0 1⟫_ℝ +
              ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single 1 1),
                EuclideanSpace.single 1 1⟫_ℝ) ^ 2) := by
      dsimp only [Pi.add_apply]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hlap', h00, h11]
    rw [hlhs]
    simp only [Fin.sum_univ_two, plateMomentMat, Matrix.trace, Matrix.diag_apply,
      Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    norm_num; ring
  have hcoer_H : α * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 ≤
      plateBilinearForm Ω₀ E₀ t ν₀ w w := by
    have hsum_eq : (∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x, ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ ^ 2 ∂μ) =
        ∫ x, (∑ i : Fin 2, ∑ j : Fin 2,
          ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ ^ 2) ∂μ := by
      have ha1 := integral_add ((hint_ij 0 0).add (hint_ij 0 1)) ((hint_ij 1 0).add (hint_ij 1 1))
      have ha2 := integral_add (hint_ij 0 0) (hint_ij 0 1)
      have ha3 := integral_add (hint_ij 1 0) (hint_ij 1 1)
      dsimp only [Pi.add_apply] at ha1 ha2 ha3
      simp only [Fin.sum_univ_two]
      linarith [ha1, ha2, ha3]
    calc α * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2
        ≤ α * ∑ i : Fin 2, ∑ j : Fin 2,
            ∫ x, ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (norm_iteratedGradient_one_sq_le_sum_entries Ω₀ w) hα.le
      _ = ∫ x, α * ∑ i : Fin 2, ∑ j : Fin 2,
            ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ ^ 2 ∂μ := by rw [hsum_eq, ← integral_const_mul]
      _ ≤ ∫ x, ∑ i : Fin 2, ∑ j : Fin 2,
            plateMomentMat (plateRigidity E₀ t ν₀) ν₀
              (Matrix.of fun r s ↦
                ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single r 1),
                  EuclideanSpace.single s 1⟫_ℝ) i j *
              ⟪TauCeti.Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
                EuclideanSpace.single j 1⟫_ℝ ∂μ := by
          refine integral_mono_ae (hint_sum_ij.const_mul α) hint_rhs ?_
          filter_upwards [hsymm_ae] with x hsymm
          simpa [α, Matrix.of_apply] using
            (plateMomentMat_frobenius_coercive hD hν₁ hν₂ hsymm).2
      _ = plateBilinearForm Ω₀ E₀ t ν₀ w w := (plateBilinearForm_eq_integral Ω₀ E₀ t ν₀ w w).symm
  have hpoin := poincare_wkp0_two_of_subset_ball hr0.le hball u
  have hdiv : ‖w‖ ^ 2 / P ≤ ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 :=
    (div_le_iff₀ hP).mpr (by simpa [P, mul_comm] using hpoin)
  calc (α / P) * ‖w‖ ^ 2 = α * (‖w‖ ^ 2 / P) := by ring
    _ ≤ α * ‖TauCeti.Wkp.iteratedGradient 1 w‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hα.le
    _ ≤ plateBilinearForm Ω₀ E₀ t ν₀ w w := hcoer_H

end Papers.arxiv_2501_16882
