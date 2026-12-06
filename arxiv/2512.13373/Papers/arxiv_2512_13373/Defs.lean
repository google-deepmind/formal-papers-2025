module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagna Wiśniewska, "Two-boost problem for
   the Newtonian potential at the infinity", arXiv:2512.13373v2,
   https://arxiv.org/abs/2512.13373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SymplecticFloer.CotangentRabinowitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for the Two-Boost Problem and Reeb Chords

This module establishes the planar configuration and phase-space coordinates, polar coordinates,
admissible Newtonian-type potentials at infinity, the perturbed Hamiltonian `H = H₀ - V`, the
high-energy threshold, and the coordinatewise `W^{1,2}` path equivalence for `arXiv:2512.13373v2`
(Jagna Wiśniewska, *Two-boost problem for the Newtonian potential at the infinity*), building
directly on the canonical `RabinowitzFloer` carriers (`CotangentW12Path`, `CotangentPathSpace`,
`cotangentRabinowitzAction`, `cotangentRabinowitzCrit`, `cotangentRabinowitzPosCrit`,
`cotangentHamVecField`, `cotangentPoissonBracket`, `IsCotangentReebChord`, `planarCoriolisHam`, and
`planarMagneticPerturbations`).

## Main declarations

* `Papers.arxiv_2512_13373.Plane`, `Papers.arxiv_2512_13373.PhaseSpace`,
  `Papers.arxiv_2512_13373.mkPlane`: configuration plane `ℝ²` and cotangent bundle `T*ℝ²`.
* `Papers.arxiv_2512_13373.radialDeriv`, `Papers.arxiv_2512_13373.angDeriv`,
  `Papers.arxiv_2512_13373.polarPt`, `Papers.arxiv_2512_13373.polarPhasePt`: radial/angular
  derivatives and polar phase-space coordinates.
* `Papers.arxiv_2512_13373.IsAdmissiblePotential`, `Papers.arxiv_2512_13373.totalHam`,
  `Papers.arxiv_2512_13373.HighEnergyCond`, `Papers.arxiv_2512_13373.cotangentBall`:
  Newtonian-type potentials at infinity (`DefV`), `H = H₀ - V` (`DefH`), high-energy threshold
  (`CondC`), and closed cotangent ball `T*B(R)`.
* `Papers.arxiv_2512_13373.w12Path_iff_coord_w1p`: equivalence between
  `RabinowitzFloer.CotangentW12Path Plane` and coordinatewise `TauCeti.W1p` regularity on `(0, 1)`.

## Source correspondence

* `DefH` (`main2.tex:101-103`): `totalHam`
* `DefV` (`main2.tex:105-107`): `IsAdmissiblePotential`
* `CondC` (`main2.tex:116-118`): `HighEnergyCond`

## Formalization notes

None in the definitions collected in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13373

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ContDiff ENNReal Interval

/-! ### Configuration Space, Cotangent Phase Space, and Polar Coordinates -/

/-- The two-dimensional configuration space `Q = ℝ²`. -/
@[nolint defsWithUnderscore]
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The continuous-dual cotangent bundle `T*ℝ² ≅ ℝ² × (ℝ²)*`. -/
@[nolint defsWithUnderscore]
abbrev PhaseSpace := Plane × StrongDual ℝ Plane

/-- Construct a vector in `Plane` from its two Cartesian coordinates `(x, y)`. -/
@[nolint defsWithUnderscore]
def mkPlane (x y : ℝ) : Plane :=
  x • EuclideanSpace.single (0 : Fin 2) 1 + y • EuclideanSpace.single (1 : Fin 2) 1

/-- Definitional expansion of `mkPlane`. -/
theorem mkPlane_def (x y : ℝ) :
    mkPlane x y =
      x • EuclideanSpace.single (0 : Fin 2) 1 + y • EuclideanSpace.single (1 : Fin 2) 1 := by
  rw [mkPlane]

/-- First coordinate of `mkPlane`. -/
@[simp]
theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := by
  simp [mkPlane]

/-- Second coordinate of `mkPlane`. -/
@[simp]
theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := by
  simp [mkPlane]

/-- Reassembling a point of `Plane` from its two coordinates. -/
theorem mkPlane_eta (q : Plane) : mkPlane (q 0) (q 1) = q := by
  ext i
  fin_cases i <;> simp

/-- Norm of `mkPlane 1 0`. -/
@[simp]
theorem norm_mkPlane_one_zero : ‖mkPlane 1 0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The radial derivative `∂_r V(q) = dV(q)(q / ‖q‖)` for `q ≠ 0` (totalized to `0` at `q = 0`). -/
@[nolint defsWithUnderscore]
def radialDeriv (V : Plane → ℝ) (q : Plane) : ℝ :=
  fderiv ℝ V q (‖q‖⁻¹ • q)

/-- Definitional expansion of `radialDeriv`. -/
theorem radialDeriv_def (V : Plane → ℝ) (q : Plane) :
    radialDeriv V q = fderiv ℝ V q (‖q‖⁻¹ • q) := by
  rw [radialDeriv]

/-- Factorization `∂_r V(q) = ‖q‖⁻¹ * dV(q)(q)`. -/
theorem radialDeriv_eq_inv_norm_mul (V : Plane → ℝ) (q : Plane) :
    radialDeriv V q = ‖q‖⁻¹ * fderiv ℝ V q q := by
  rw [radialDeriv_def, map_smul, smul_eq_mul]

/-- The angular derivative `∂_θ V(q) = dV(q)(-q₂, q₁)` on `ℝ²`. -/
@[nolint defsWithUnderscore]
def angDeriv (V : Plane → ℝ) (q : Plane) : ℝ :=
  fderiv ℝ V q (RabinowitzFloer.planarRotVec q)

/-- Definitional expansion of `angDeriv`. -/
theorem angDeriv_def (V : Plane → ℝ) (q : Plane) :
    angDeriv V q = fderiv ℝ V q (RabinowitzFloer.planarRotVec q) := by
  rw [angDeriv]

/-- Polar coordinate map `(r, θ) ↦ (r cos θ, r sin θ)` on `ℝ²`. -/
@[nolint defsWithUnderscore]
def polarPt (r θ : ℝ) : Plane :=
  mkPlane (r * Real.cos θ) (r * Real.sin θ)

/-- Definitional expansion of `polarPt`. -/
theorem polarPt_def (r θ : ℝ) :
    polarPt r θ = mkPlane (r * Real.cos θ) (r * Real.sin θ) := by
  rw [polarPt]

/-- First coordinate of `polarPt`. -/
@[simp]
theorem polarPt_apply_zero (r θ : ℝ) : polarPt r θ 0 = r * Real.cos θ := by
  rw [polarPt_def, mkPlane_apply_zero]

/-- Second coordinate of `polarPt`. -/
@[simp]
theorem polarPt_apply_one (r θ : ℝ) : polarPt r θ 1 = r * Real.sin θ := by
  rw [polarPt_def, mkPlane_apply_one]

/-- Euclidean norm of `polarPt r θ` for `0 ≤ r`. -/
theorem norm_polarPt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPt r θ‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, polarPt_apply_zero, polarPt_apply_one]
  calc
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Polar phase-space coordinates `(r, θ, p_r, p_θ) ↦ (q, p)` for `r > 0`. -/
@[nolint defsWithUnderscore]
def polarPhasePt (r θ pr pθ : ℝ) : PhaseSpace :=
  (polarPt r θ, InnerProductSpace.toDual ℝ Plane
    (mkPlane (pr * Real.cos θ + (pθ / r) * Real.sin θ)
      (pr * Real.sin θ - (pθ / r) * Real.cos θ)))

/-- Base projection of `polarPhasePt`. -/
@[simp]
theorem polarPhasePt_fst (r θ pr pθ : ℝ) : (polarPhasePt r θ pr pθ).1 = polarPt r θ := by
  rw [polarPhasePt]

/-- Fiber projection of `polarPhasePt`. -/
theorem polarPhasePt_snd (r θ pr pθ : ℝ) :
    (polarPhasePt r θ pr pθ).2 =
      InnerProductSpace.toDual ℝ Plane
        (mkPlane (pr * Real.cos θ + (pθ / r) * Real.sin θ)
          (pr * Real.sin θ - (pθ / r) * Real.cos θ)) := by
  rw [polarPhasePt]

/-- Radial momentum evaluated at `polarPhasePt`. -/
theorem radialMom_polarPhasePt {r : ℝ} (hr : 0 < r) (θ pr pθ : ℝ) :
    RabinowitzFloer.planarRadialMom (polarPhasePt r θ pr pθ) = pr := by
  rw [RabinowitzFloer.planarRadialMom_eq_coords, polarPhasePt_fst, polarPhasePt_snd,
    norm_polarPt hr.le, RabinowitzFloer.planarMomVec_toDual, mkPlane_apply_zero,
    mkPlane_apply_one, polarPt_apply_zero, polarPt_apply_one]
  have htrig :
      (pr * Real.cos θ + pθ / r * Real.sin θ) * (r * Real.cos θ) +
        (pr * Real.sin θ - pθ / r * Real.cos θ) * (r * Real.sin θ) =
      pr * r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    ring
  rw [htrig, Real.cos_sq_add_sin_sq, mul_one, mul_div_cancel_right₀ pr hr.ne']

/-- Angular momentum evaluated at `polarPhasePt`. -/
theorem angMom_polarPhasePt {r : ℝ} (hr : 0 < r) (θ pr pθ : ℝ) :
    RabinowitzFloer.planarAngMom (polarPhasePt r θ pr pθ) = pθ := by
  rw [RabinowitzFloer.planarAngMom_def, polarPhasePt_fst, polarPhasePt_snd,
    RabinowitzFloer.planarMomVec_toDual, mkPlane_apply_zero, mkPlane_apply_one,
    polarPt_apply_zero, polarPt_apply_one]
  have htrig :
      (pr * Real.cos θ + pθ / r * Real.sin θ) * (r * Real.sin θ) -
        (pr * Real.sin θ - pθ / r * Real.cos θ) * (r * Real.cos θ) =
      (pθ / r * r) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    ring
  rw [htrig, Real.cos_sq_add_sin_sq, mul_one, div_mul_cancel₀ pθ hr.ne']

/-- Coriolis Hamiltonian `H₀` evaluated at `polarPhasePt`. -/
theorem planarCoriolisHam_polarPhasePt {r : ℝ} (hr : 0 < r) (θ pr pθ : ℝ) :
    RabinowitzFloer.planarCoriolisHam (polarPhasePt r θ pr pθ) =
      pr ^ 2 / 2 + pθ ^ 2 / (2 * r ^ 2) + pθ := by
  have hne : polarPt r θ ≠ 0 := by
    intro h0
    have := norm_polarPt hr.le θ
    rw [h0, norm_zero] at this
    linarith
  rw [RabinowitzFloer.planarCoriolisHam_eq_polar (by rw [polarPhasePt_fst]; exact hne),
    radialMom_polarPhasePt hr, angMom_polarPhasePt hr, polarPhasePt_fst, norm_polarPt hr.le]

/-- Radial derivative `radialDeriv` equals the derivative with respect to `r` in polar
coordinates. -/
theorem radialDeriv_polarPt {V : Plane → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hV : DifferentiableAt ℝ V (polarPt r θ)) :
    deriv (fun ρ ↦ V (polarPt ρ θ)) r = radialDeriv V (polarPt r θ) := by
  have hcurve : HasDerivAt (fun ρ ↦ polarPt ρ θ)
      (mkPlane (Real.cos θ) (Real.sin θ)) r := by
    have h1 := ((hasDerivAt_id r).mul_const (Real.cos θ)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2 := ((hasDerivAt_id r).mul_const (Real.sin θ)).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    exact (h1.add h2).congr_deriv (by ext i; fin_cases i <;> simp [mkPlane])
  refine (hV.hasFDerivAt.comp_hasDerivAt r hcurve).deriv.trans ?_
  rw [radialDeriv_def, norm_polarPt hr.le]
  congr 1
  ext i
  fin_cases i <;> simp [hr.ne']

/-- Angular derivative `angDeriv` equals the derivative with respect to `θ` in polar
coordinates. -/
theorem angDeriv_polarPt {V : Plane → ℝ} {r θ : ℝ}
    (hV : DifferentiableAt ℝ V (polarPt r θ)) :
    deriv (fun φ ↦ V (polarPt r φ)) θ = angDeriv V (polarPt r θ) := by
  have hcurve :
      HasDerivAt (fun φ ↦ polarPt r φ) (RabinowitzFloer.planarRotVec (polarPt r θ)) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    exact (h1.add h2).congr_deriv
      (by
        ext i
        fin_cases i <;>
          simp [RabinowitzFloer.planarRotVec_apply_zero, RabinowitzFloer.planarRotVec_apply_one,
            mul_comm])
  exact (hV.hasFDerivAt.comp_hasDerivAt θ hcurve).deriv

/-! ### Admissible Potentials, Perturbed Hamiltonian `H = H₀ - V`, and Thresholds -/

/-- Admissibility of a smooth non-negative potential `V ∈ C^∞(ℝ²)` with Newtonian decay
`V(q) ≤ a / ‖q‖` and virial condition `∂_r V(q) + (2 / ‖q‖) V(q) ≥ 0` for `‖q‖ > R₁` (`DefV`). -/
@[nolint defsWithUnderscore]
def IsAdmissiblePotential (V : Plane → ℝ) (R₁ a : ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ q : Plane, 0 ≤ V q) ∧ 0 < a ∧
    ∀ q : Plane, R₁ < ‖q‖ → V q ≤ a / ‖q‖ ∧ 0 ≤ radialDeriv V q + 2 / ‖q‖ * V q

/-- Characterization of `IsAdmissiblePotential`. -/
theorem isAdmissiblePotential_iff (V : Plane → ℝ) (R₁ a : ℝ) :
    IsAdmissiblePotential V R₁ a ↔
      ContDiff ℝ ∞ V ∧ (∀ q : Plane, 0 ≤ V q) ∧ 0 < a ∧
        ∀ q : Plane, R₁ < ‖q‖ → V q ≤ a / ‖q‖ ∧ 0 ≤ radialDeriv V q + 2 / ‖q‖ * V q := by
  rw [IsAdmissiblePotential]

/-- The perturbed Hamiltonian `H(q, p) = H₀(q, p) - V(q)` (`DefH`). -/
@[nolint defsWithUnderscore]
def totalHam (V : Plane → ℝ) (x : PhaseSpace) : ℝ :=
  RabinowitzFloer.planarCoriolisHam x - V x.1

/-- Definitional expansion of `totalHam`. -/
theorem totalHam_def (V : Plane → ℝ) (x : PhaseSpace) :
    totalHam V x = RabinowitzFloer.planarCoriolisHam x - V x.1 := by
  rw [totalHam]

/-- Smoothness of `totalHam V` when `V` is smooth. -/
theorem contDiff_totalHam {V : Plane → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (totalHam V) := by
  have heq : totalHam V = fun x : PhaseSpace ↦ RabinowitzFloer.planarCoriolisHam x - V x.1 :=
    funext (totalHam_def V)
  rw [heq]
  exact (RabinowitzFloer.contDiff_planarCoriolisHam.of_le le_top).sub (hV.comp contDiff_fst)

/-- High-energy threshold `c > max { (32 a²)^{1/3}, √(4 a (3 R₁ + 2 (2 a)^{1/3})) }` (`CondC`). -/
@[nolint defsWithUnderscore]
def HighEnergyCond (a R₁ c : ℝ) : Prop :=
  max ((32 * a ^ 2) ^ ((1 : ℝ) / 3))
    (Real.sqrt (4 * a * (3 * R₁ + 2 * (2 * a) ^ ((1 : ℝ) / 3)))) < c

/-- Characterization of `HighEnergyCond`. -/
theorem highEnergyCond_iff (a R₁ c : ℝ) :
    HighEnergyCond a R₁ c ↔
      max ((32 * a ^ 2) ^ ((1 : ℝ) / 3))
        (Real.sqrt (4 * a * (3 * R₁ + 2 * (2 * a) ^ ((1 : ℝ) / 3)))) < c := by
  rw [HighEnergyCond]

/-- Positivity of any energy satisfying `HighEnergyCond`. -/
theorem highEnergyCond_pos {a R₁ c : ℝ} (ha : 0 < a) (hc : HighEnergyCond a R₁ c) : 0 < c := by
  rw [highEnergyCond_iff] at hc
  have h1 : 0 < (32 * a ^ 2) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  exact lt_of_lt_of_le h1 (le_max_left _ _) |>.trans hc

/-- The cotangent bundle `T*B(R) = {(q, p) ∈ T*ℝ² | ‖q‖ ≤ R}` over the closed ball `B(R)`. -/
@[nolint defsWithUnderscore]
def cotangentBall (R : ℝ) : Set PhaseSpace :=
  {x | x.1 ∈ Metric.closedBall (0 : Plane) R}

/-- Definitional expansion of `cotangentBall`. -/
theorem cotangentBall_def (R : ℝ) :
    cotangentBall R = {x : PhaseSpace | x.1 ∈ Metric.closedBall (0 : Plane) R} := by
  rw [cotangentBall]

/-- Membership characterization for `cotangentBall`. -/
@[simp]
theorem mem_cotangentBall_iff (R : ℝ) (x : PhaseSpace) :
    x ∈ cotangentBall R ↔ ‖x.1‖ ≤ R := by
  rw [cotangentBall_def, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]

/-! ### Coordinatewise `TauCeti.W1p` Equivalence for `CotangentW12Path Plane` -/

/-- Equivalence between `RabinowitzFloer.CotangentW12Path Plane` and coordinatewise membership in
`TauCeti.W1p` (`W^{1,2}(0, 1)`). -/
theorem w12Path_iff_coord_w1p (w : C(Set.Icc (0 : ℝ) 1, PhaseSpace)) :
    (∃ v : RabinowitzFloer.CotangentW12Path Plane, v.toContinuousMap = w) ↔
      (∀ i : Fin 2,
        (⟨fun t ↦ (w t).1 i, (EuclideanSpace.proj (ι := Fin 2) i).continuous.comp
          (continuous_fst.comp w.continuous)⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
          Set.range (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)) ∧
      (∀ i : Fin 2,
        (⟨fun t ↦ RabinowitzFloer.planarMomVec (w t).2 i,
          (EuclideanSpace.proj (ι := Fin 2) i).continuous.comp
            ((RabinowitzFloer.contDiff_planarMomVec (n := ⊤)).continuous.comp
              (continuous_snd.comp w.continuous))⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
          Set.range (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)) := by
  let fq : Fin 2 → PhaseSpace →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj (ι := Fin 2) i).comp
      (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))
  let fp : Fin 2 → PhaseSpace →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj (ι := Fin 2) i).comp
      ((InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ Plane (StrongDual ℝ Plane)))
  constructor
  · rintro ⟨v, rfl⟩
    have hv := v.hasWeakLineDerivOn_weakDeriv
    have hv2 := v.memLp_weakDeriv
    have hint := v.intervalIntegrable_weakDeriv
    have hintIoo : IntegrableOn v.weakDeriv (Set.Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hint
    have hcoord (L : PhaseSpace →L[ℝ] ℝ) :
        (⟨fun t ↦ L (v.toContinuousMap t), L.continuous.comp v.toContinuousMap.continuous⟩ :
          C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
          Set.range (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one) := by
      rw [TauCeti.W1p.mem_range_intervalRepresentativeL_iff zero_lt_one]
      have hLw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
          (fun t ↦ L (v t)) (fun t ↦ L (v.weakDeriv t)) 1 :=
        hv.clm_comp L
      have hLc : ContinuousOn (fun t ↦ L (v t)) (Set.Icc 0 1) :=
        L.continuous.comp_continuousOn v.continuousOn
      have hLi : IntegrableOn (fun t ↦ L (v.weakDeriv t)) (Set.Ioo 0 1) :=
        L.integrable_comp hintIoo
      refine ⟨hLw.absolutelyContinuousOnInterval hLi hLc EventuallyEq.rfl zero_le_one, ?_⟩
      have hae := hLw.ae_hasDerivAt (hLc.mono Set.Ioo_subset_Icc_self) EventuallyEq.rfl zero_le_one
      have hLp : MemLp (fun t ↦ L (v.weakDeriv t)) 2 (volume.restrict (Set.Ioo 0 1)) :=
        L.comp_memLp' hv2
      refine hLp.ae_eq ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae] with t ht hmem
      exact (ht (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        Set.Ioo_subset_Ioc_self hmem)).deriv.symm
    refine ⟨fun i ↦ hcoord (fq i), fun i ↦ ?_⟩
    have hfp : (fun t ↦ fp i (v.toContinuousMap t)) =
        fun t ↦ RabinowitzFloer.planarMomVec (v.toContinuousMap t).2 i :=
      funext fun t ↦ by
        dsimp only [fp]
        rw [RabinowitzFloer.planarMomVec_def]
        rfl
    simpa only [hfp] using hcoord (fp i)
  · rintro ⟨hq, hp⟩
    have hq_ac : ∀ i : Fin 2,
        AbsolutelyContinuousOnInterval (fun t ↦ (w (Set.projIcc 0 1 zero_le_one t)).1 i) 0 1 ∧
        MemLp (deriv (fun t ↦ (w (Set.projIcc 0 1 zero_le_one t)).1 i)) 2
          (volume.restrict (Set.Ioo 0 1)) := fun i ↦ by
      have hi := hq i
      rw [TauCeti.W1p.mem_range_intervalRepresentativeL_iff zero_lt_one] at hi
      exact hi
    have hp_ac : ∀ i : Fin 2,
        AbsolutelyContinuousOnInterval
          (fun t ↦ RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one t)).2 i) 0 1 ∧
        MemLp (deriv
          (fun t ↦ RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one t)).2 i)) 2
          (volume.restrict (Set.Ioo 0 1)) := fun i ↦ by
      have hi := hp i
      rw [TauCeti.W1p.mem_range_intervalRepresentativeL_iff zero_lt_one] at hi
      exact hi
    let v' : ℝ → PhaseSpace := fun t ↦
      (mkPlane
        (deriv (fun s ↦ (w (Set.projIcc 0 1 zero_le_one s)).1 0) t)
        (deriv (fun s ↦ (w (Set.projIcc 0 1 zero_le_one s)).1 1) t),
       InnerProductSpace.toDual ℝ Plane
         (mkPlane
           (deriv (fun s ↦ RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one s)).2 0) t)
           (deriv (fun s ↦
             RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one s)).2 1) t)))
    let eq0 : ℝ →L[ℝ] PhaseSpace :=
      (ContinuousLinearMap.inl ℝ Plane (StrongDual ℝ Plane)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) 1))
    let eq1 : ℝ →L[ℝ] PhaseSpace :=
      (ContinuousLinearMap.inl ℝ Plane (StrongDual ℝ Plane)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) 1))
    let ep0 : ℝ →L[ℝ] PhaseSpace :=
      (ContinuousLinearMap.inr ℝ Plane (StrongDual ℝ Plane)).comp
        ((InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) 1)))
    let ep1 : ℝ →L[ℝ] PhaseSpace :=
      (ContinuousLinearMap.inr ℝ Plane (StrongDual ℝ Plane)).comp
        ((InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) 1)))
    have hv'eq : v' = fun t ↦
        eq0 (deriv (fun s ↦ (w (Set.projIcc 0 1 zero_le_one s)).1 0) t) +
        eq1 (deriv (fun s ↦ (w (Set.projIcc 0 1 zero_le_one s)).1 1) t) +
        ep0 (deriv (fun s ↦
          RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one s)).2 0) t) +
        ep1 (deriv (fun s ↦
          RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one s)).2 1) t) := by
      funext t
      refine Prod.ext ?_ ?_
      · simp [v', mkPlane, eq0, eq1, ep0, ep1]
      · simp [v', mkPlane, eq0, eq1, ep0, ep1]
    have hweq : (fun t ↦ w (Set.projIcc 0 1 zero_le_one t)) = fun t ↦
        eq0 ((w (Set.projIcc 0 1 zero_le_one t)).1 0) +
        eq1 ((w (Set.projIcc 0 1 zero_le_one t)).1 1) +
        ep0 (RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one t)).2 0) +
        ep1 (RabinowitzFloer.planarMomVec (w (Set.projIcc 0 1 zero_le_one t)).2 1) := by
      funext t
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp [eq0, eq1, ep0, ep1]
      · apply (InnerProductSpace.toDual ℝ Plane).symm.injective
        ext i
        fin_cases i <;> simp [eq0, eq1, ep0, ep1, RabinowitzFloer.planarMomVec_def]
    have hw_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
        (fun t ↦ w (Set.projIcc 0 1 zero_le_one t)) v' 1 := by
      rw [hweq, hv'eq]
      exact ((((hq_ac 0).1.hasWeakLineDerivOn.clm_comp eq0).add
        ((hq_ac 1).1.hasWeakLineDerivOn.clm_comp eq1)).add
        ((hp_ac 0).1.hasWeakLineDerivOn.clm_comp ep0)).add
        ((hp_ac 1).1.hasWeakLineDerivOn.clm_comp ep1)
    have hv'_memLp : MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) := by
      rw [hv'eq]
      exact (((eq0.comp_memLp' (hq_ac 0).2).add (eq1.comp_memLp' (hq_ac 1).2)).add
        (ep0.comp_memLp' (hp_ac 0).2)).add (ep1.comp_memLp' (hp_ac 1).2)
    exact ⟨⟨w, ⟨v', hw_weak, hv'_memLp⟩⟩, rfl⟩

end Papers.arxiv_2512_13373

end
