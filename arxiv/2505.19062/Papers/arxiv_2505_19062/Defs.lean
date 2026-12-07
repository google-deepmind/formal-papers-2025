module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Richard Löscher, Olaf
   Steinbach, Huidong Yang, "State-based nested iteration solution of optimal control problems
   with PDE constraints", arXiv:2505.19062v1, https://arxiv.org/abs/2505.19062. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Normed.Interpolation.RealMethod

/-!
# Abstract Optimal Control Setting and Variational Formulations

This module establishes the abstract functional-analytic setting of Langer, Löscher, Steinbach,
and Yang (`arXiv:2505.19062`, Section 2.1–2.2) on canonical real Hilbert spaces and Gelfand
triples `X ↪ H_X ↪ X*` and `Y ↪ H_Y ↪ Y*`:

* Energy norms `energyNorm D y = √⟨D y, y⟩` and `dualEnergyNorm A hA u = √⟨u, A⁻¹ u⟩` for
  self-adjoint elliptic operators, together with Cauchy–Schwarz, triangle inequality, and norm
  equivalence bounds.
* The reduced state operator `S = B* A⁻¹ B : Y →L[ℝ] StrongDual ℝ Y` (`reducedOperator`), its
  exact ellipticity constant `c₁^S = c₁^A (c₁^B / c₂^A)²`, boundedness constant
  `c₂^S = (c₂^B)² / c₁^A`, and norm identity `‖y‖_S = ‖B y‖_{A⁻¹}`.
* The regularized bilinear form `a_ρ(u, v) = ⟨ι_Y u, ι_Y v⟩_{H_Y} + ρ ⟨D u, v⟩_{Y*, Y}`
  (`regularizedBilin`), the cost functionals `abstractCost` and `reducedCost`, the exact state
  solution `stateSolution` of the unconstrained variational formulation, and the discrete Galerkin
  state solution `galerkinStateSolution`.
* The inverse of the adjoint state operator `adjointInv : StrongDual ℝ Y →L[ℝ] X` and the
  canonical compatible couple `gelfandCouple` for real interpolation spaces `[H_Y, Y]_{|s}`.

## Main declarations

* `Papers.arxiv_2505_19062.energyNorm`, `dualEnergyNorm`: operator-induced energy norms.
* `Papers.arxiv_2505_19062.reducedOperator`: the self-adjoint elliptic operator `B* A⁻¹ B`.
* `Papers.arxiv_2505_19062.regularizedBilin`: the state-based bilinear form
  `⟨ι_Y ·, ι_Y ·⟩ + ρ ⟨D ·, ·⟩`.
* `Papers.arxiv_2505_19062.abstractCost`, `reducedCost`: tracking-type cost functionals.
* `Papers.arxiv_2505_19062.stateSolution`, `galerkinStateSolution`: unique continuous and
  Galerkin variational solutions.
* `Papers.arxiv_2505_19062.adjointInv`: continuous inverse of the adjoint operator `B*`.
* `Papers.arxiv_2505_19062.gelfandCouple`: compatible couple `(H_Y, Y)` for interpolation.

## Source correspondence

* `LLSY2024MCRF.tex` (`arXiv:2505.19062`), Section 2.1
  (Eq. (2.1),
  Eq. (2.2),
  Eq. (2.3),
  Eq. (2.4),
  Eq. (2.5),
  Eq. (2.6), Eq. (2.7)) and
  Section 2.2 (Eq. (2.12)).

## Formalization Notes

At line 880 of `LLSY2024MCRF.tex`, the replacement operator `D` is written as `D : X → X*` without
explicitly stating self-adjointness, whereas lines 879, 895, and 1081 use `D : Y → Y*` and the
proofs of Lemma 1 and Lemma 5 rely on symmetry of `D` (Cauchy–Schwarz for `⟨D ·, ·⟩`). Throughout
this formalization, `D : Y →L[ℝ] StrongDual ℝ Y` is taken to be symmetric and elliptic.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2505_19062

section EnergyNorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The energy seminorm `‖v‖_D = √(D v v)` induced by a continuous bilinear form
`D : V →L[ℝ] StrongDual ℝ V`. -/
def energyNorm (D : V →L[ℝ] StrongDual ℝ V) (v : V) : ℝ :=
  Real.sqrt (D v v)

/-- Definitional unfolding of `energyNorm`. -/
theorem energyNorm_def (D : V →L[ℝ] StrongDual ℝ V) (v : V) :
    energyNorm D v = Real.sqrt (D v v) := by
  rfl

/-- The energy norm is nonnegative. -/
theorem energyNorm_nonneg (D : V →L[ℝ] StrongDual ℝ V) (v : V) :
    0 ≤ energyNorm D v :=
  Real.sqrt_nonneg _

/-- The energy norm of zero is zero. -/
@[simp]
theorem energyNorm_zero (D : V →L[ℝ] StrongDual ℝ V) :
    energyNorm D 0 = 0 := by
  simp [energyNorm_def]

/-- The energy norm is invariant under negation. -/
@[simp]
theorem energyNorm_neg (D : V →L[ℝ] StrongDual ℝ V) (v : V) :
    energyNorm D (-v) = energyNorm D v := by
  simp [energyNorm_def]

/-- The energy norm scales homogeneously. -/
theorem energyNorm_smul (D : V →L[ℝ] StrongDual ℝ V) (c : ℝ) (v : V) :
    energyNorm D (c • v) = |c| * energyNorm D v := by
  rw [energyNorm_def, energyNorm_def, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- For a positive semidefinite form `D`, the square of `energyNorm D v` is `D v v`. -/
theorem energyNorm_sq {D : V →L[ℝ] StrongDual ℝ V} (hpos : ∀ v : V, 0 ≤ D v v) (v : V) :
    energyNorm D v ^ 2 = D v v :=
  Real.sq_sqrt (hpos v)

/-- For a coercive form `D`, the square of `energyNorm D v` is `D v v`. -/
theorem energyNorm_sq_of_isCoercive {D : V →L[ℝ] StrongDual ℝ V} (hD : IsCoercive D) (v : V) :
    energyNorm D v ^ 2 = D v v :=
  energyNorm_sq hD.apply_self_nonneg v

/-- Expansion of `D (u + t • v) (u + t • v)` for a symmetric bilinear form `D`. -/
private lemma symm_quad_add_smul {D : V →L[ℝ] StrongDual ℝ V}
    (hsym : ∀ x y : V, D x y = D y x) (u v : V) (t : ℝ) :
    D (u + t • v) (u + t • v) = D u u + 2 * t * D u v + t ^ 2 * D v v := by
  have hvu : D v u = D u v := hsym v u
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hvu]
  ring

/-- Cauchy–Schwarz inequality `|D u v| ≤ ‖u‖_D * ‖v‖_D` for a symmetric positive semidefinite
bilinear form `D`. -/
theorem abs_apply_le_energyNorm_mul {D : V →L[ℝ] StrongDual ℝ V}
    (hsym : ∀ x y : V, D x y = D y x) (hpos : ∀ x : V, 0 ≤ D x x) (u v : V) :
    |D u v| ≤ energyNorm D u * energyNorm D v := by
  have hdisc : (D u v) ^ 2 ≤ D u u * D v v := by
    by_cases hvv : D v v = 0
    · rw [hvv, mul_zero]
      have h0 : ∀ t : ℝ, 0 ≤ D u u + 2 * t * D u v := fun t ↦ by
        have h := hpos (u + t • v)
        rw [symm_quad_add_smul hsym u v t, hvv, mul_zero, add_zero] at h
        exact h
      have huv : D u v = 0 := by
        by_contra hne
        have h := h0 (-(D u u + 1) / (2 * D u v))
        have hmul : 2 * (-(D u u + 1) / (2 * D u v)) * D u v = -(D u u + 1) := by
          field_simp [hne]
        linarith
      rw [huv]; simp
    · have hvv_pos : 0 < D v v := lt_of_le_of_ne (hpos v) (Ne.symm hvv)
      have h := hpos (u + (-(D u v / D v v)) • v)
      rw [symm_quad_add_smul hsym u v (-(D u v / D v v))] at h
      have hcalc : D u u + 2 * -(D u v / D v v) * D u v + (-(D u v / D v v)) ^ 2 * D v v =
          (D u u * D v v - (D u v) ^ 2) / D v v := by
        field_simp [hvv_pos.ne']
        ring
      rw [hcalc, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hsq : |D u v| ^ 2 ≤ (energyNorm D u * energyNorm D v) ^ 2 := by
    rw [sq_abs, mul_pow, energyNorm_sq hpos u, energyNorm_sq hpos v]
    exact hdisc
  have hrhs : 0 ≤ energyNorm D u * energyNorm D v :=
    mul_nonneg (energyNorm_nonneg D u) (energyNorm_nonneg D v)
  nlinarith [abs_nonneg (D u v), hrhs]

/-- Signed Cauchy–Schwarz inequality `D u v ≤ ‖u‖_D * ‖v‖_D` for symmetric positive semidefinite
`D`. -/
theorem apply_le_energyNorm_mul {D : V →L[ℝ] StrongDual ℝ V}
    (hsym : ∀ x y : V, D x y = D y x) (hpos : ∀ x : V, 0 ≤ D x x) (u v : V) :
    D u v ≤ energyNorm D u * energyNorm D v :=
  (le_abs_self _).trans (abs_apply_le_energyNorm_mul hsym hpos u v)

/-- Triangle inequality `‖u + v‖_D ≤ ‖u‖_D + ‖v‖_D` for symmetric positive semidefinite `D`. -/
theorem energyNorm_add_le {D : V →L[ℝ] StrongDual ℝ V}
    (hsym : ∀ x y : V, D x y = D y x) (hpos : ∀ x : V, 0 ≤ D x x) (u v : V) :
    energyNorm D (u + v) ≤ energyNorm D u + energyNorm D v := by
  have hsq : energyNorm D (u + v) ^ 2 ≤ (energyNorm D u + energyNorm D v) ^ 2 := by
    rw [energyNorm_sq hpos (u + v)]
    have hexp : D (u + v) (u + v) = D u u + 2 * D u v + D v v := by
      have h := symm_quad_add_smul hsym u v 1
      simpa using h
    rw [hexp, add_sq, energyNorm_sq hpos u, energyNorm_sq hpos v]
    linarith [apply_le_energyNorm_mul hsym hpos u v]
  nlinarith [energyNorm_nonneg D (u + v), energyNorm_nonneg D u, energyNorm_nonneg D v]

/-- Triangle inequality for differences `‖u - v‖_D ≤ ‖u‖_D + ‖v‖_D`. -/
theorem energyNorm_sub_le {D : V →L[ℝ] StrongDual ℝ V}
    (hsym : ∀ x y : V, D x y = D y x) (hpos : ∀ x : V, 0 ≤ D x x) (u v : V) :
    energyNorm D (u - v) ≤ energyNorm D u + energyNorm D v := by
  rw [sub_eq_add_neg]
  exact (energyNorm_add_le hsym hpos u (-v)).trans (by rw [energyNorm_neg])

/-- Reverse triangle inequality via a midpoint `‖u - w‖_D ≤ ‖u - v‖_D + ‖v - w‖_D`. -/
theorem energyNorm_sub_le_add {D : V →L[ℝ] StrongDual ℝ V}
    (hsym : ∀ x y : V, D x y = D y x) (hpos : ∀ x : V, 0 ≤ D x x) (u v w : V) :
    energyNorm D (u - w) ≤ energyNorm D (u - v) + energyNorm D (v - w) := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h]
  exact energyNorm_add_le hsym hpos (u - v) (v - w)

/-- Symmetry of energy distance `‖u - v‖_D = ‖v - u‖_D`. -/
theorem energyNorm_sub_comm (D : V →L[ℝ] StrongDual ℝ V) (u v : V) :
    energyNorm D (u - v) = energyNorm D (v - u) := by
  rw [← neg_sub, energyNorm_neg]

/-- Lower norm comparison `√c₁ * ‖v‖ ≤ ‖v‖_D` from coercivity `c₁ * ‖v‖² ≤ D v v`. -/
theorem sqrt_mul_norm_le_energyNorm {D : V →L[ℝ] StrongDual ℝ V} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hcoer : ∀ v : V, c₁ * ‖v‖ ^ 2 ≤ D v v) (v : V) :
    Real.sqrt c₁ * ‖v‖ ≤ energyNorm D v := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hc₁]
  exact Real.sqrt_le_sqrt (hcoer v)

/-- Upper norm comparison `‖v‖_D ≤ √c₂ * ‖v‖` from boundedness `‖D v‖ ≤ c₂ * ‖v‖`. -/
theorem energyNorm_le_sqrt_mul_norm {D : V →L[ℝ] StrongDual ℝ V} {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hbdd : ∀ v : V, ‖D v‖ ≤ c₂ * ‖v‖) (v : V) :
    energyNorm D v ≤ Real.sqrt c₂ * ‖v‖ := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hc₂]
  refine Real.sqrt_le_sqrt ?_
  calc
    D v v ≤ |D v v| := le_abs_self _
    _ = ‖D v v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖D v‖ * ‖v‖ := (D v).le_opNorm v
    _ ≤ (c₂ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hbdd v) (norm_nonneg v)
    _ = c₂ * ‖v‖ ^ 2 := by ring

/-- Upper norm comparison `‖v‖_D ≤ √‖D‖ * ‖v‖` using the operator norm of `D`. -/
theorem energyNorm_le_sqrt_opNorm_mul_norm (D : V →L[ℝ] StrongDual ℝ V) (v : V) :
    energyNorm D v ≤ Real.sqrt ‖D‖ * ‖v‖ :=
  energyNorm_le_sqrt_mul_norm (norm_nonneg D) (fun w ↦ D.le_opNorm w) v

/-- For a coercive form `D`, `‖v‖_D = 0` iff `v = 0`. -/
theorem energyNorm_eq_zero_iff {D : V →L[ℝ] StrongDual ℝ V} (hD : IsCoercive D) {v : V} :
    energyNorm D v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, energyNorm_zero]⟩
  obtain ⟨C, hC, hle⟩ := hD
  have hDv : D v v = 0 := by
    have hsq := energyNorm_sq (fun w ↦ (by positivity : 0 ≤ C * ‖w‖ * ‖w‖).trans (hle w)) v
    rw [h] at hsq
    linarith
  have hv0 : C * ‖v‖ ^ 2 ≤ 0 := by
    have := hDv ▸ hle v
    linarith [show C * ‖v‖ * ‖v‖ = C * ‖v‖ ^ 2 by ring]
  have hsq0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hv0 hC
  have hnorm : ‖v‖ = 0 := by
    nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
  exact norm_eq_zero.mp hnorm

end EnergyNorm

section DualEnergy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The dual energy norm `‖u‖_{A⁻¹} = √⟨u, A⁻¹ u⟩` on `StrongDual ℝ X` induced by a coercive
operator `A : X →L[ℝ] StrongDual ℝ X`. -/
def dualEnergyNorm (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A) (u : StrongDual ℝ X) : ℝ :=
  Real.sqrt (u (hA.solutionOfFunctional u))

/-- Definitional unfolding of `dualEnergyNorm`. -/
theorem dualEnergyNorm_def (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (u : StrongDual ℝ X) :
    dualEnergyNorm A hA u = Real.sqrt (u (hA.solutionOfFunctional u)) := by
  rfl

/-- The dual energy norm is nonnegative. -/
theorem dualEnergyNorm_nonneg (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (u : StrongDual ℝ X) :
    0 ≤ dualEnergyNorm A hA u :=
  Real.sqrt_nonneg _

/-- The dual pairing `u (A⁻¹ u)` equals `A (A⁻¹ u) (A⁻¹ u)`. -/
theorem apply_solutionOfFunctional_self_eq (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (u : StrongDual ℝ X) :
    u (hA.solutionOfFunctional u) =
      A (hA.solutionOfFunctional u) (hA.solutionOfFunctional u) :=
  (hA.apply_solutionOfFunctional_eq u (hA.solutionOfFunctional u)).symm

/-- Nonnegativity of `u (A⁻¹ u)`. -/
theorem apply_solutionOfFunctional_self_nonneg (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (u : StrongDual ℝ X) :
    0 ≤ u (hA.solutionOfFunctional u) := by
  rw [apply_solutionOfFunctional_self_eq]
  exact hA.apply_self_nonneg _

/-- The square of `dualEnergyNorm A hA u` is `u (A⁻¹ u)`. -/
theorem dualEnergyNorm_sq (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (u : StrongDual ℝ X) :
    dualEnergyNorm A hA u ^ 2 = u (hA.solutionOfFunctional u) :=
  Real.sq_sqrt (apply_solutionOfFunctional_self_nonneg A hA u)

/-- `‖u‖_{A⁻¹}` equals `‖A⁻¹ u‖_A`. -/
theorem dualEnergyNorm_eq_energyNorm_solution (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (u : StrongDual ℝ X) :
    dualEnergyNorm A hA u = energyNorm A (hA.solutionOfFunctional u) := by
  rw [dualEnergyNorm_def, energyNorm_def, apply_solutionOfFunctional_self_eq]

/-- Norm equivalence bounds between `dualEnergyNorm A hA u` and `‖u‖` on `X*` for coercive
bounded `A` (`c₁^A * ‖x‖² ≤ A x x`, `‖A x‖ ≤ c₂^A * ‖x‖`). -/
theorem dualEnergyNorm_bounds {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcoer : ∀ x : X, c₁ * ‖x‖ ^ 2 ≤ A x x) (hbdd : ∀ x : X, ‖A x‖ ≤ c₂ * ‖x‖)
    (u : StrongDual ℝ X) :
    (Real.sqrt c₁ / c₂) * ‖u‖ ≤ dualEnergyNorm A hA u ∧
      dualEnergyNorm A hA u ≤ (1 / Real.sqrt c₁) * ‖u‖ := by
  set x := hA.solutionOfFunctional u
  have hAx : A x = u := by
    ext v
    exact hA.apply_solutionOfFunctional_eq u v
  have hnorm_u_le : ‖u‖ ≤ c₂ * ‖x‖ := hAx ▸ hbdd x
  have hcoer_x : c₁ * ‖x‖ ^ 2 ≤ A x x := hcoer x
  have hsq : dualEnergyNorm A hA u ^ 2 = A x x := by
    rw [dualEnergyNorm_sq, apply_solutionOfFunctional_self_eq]
  have hle_upper : A x x ≤ ‖u‖ * ‖x‖ := by
    rw [← apply_solutionOfFunctional_self_eq]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using u.le_opNorm x)
  have hx_le : ‖x‖ ≤ ‖u‖ / c₁ := by
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0]; positivity
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      rw [le_div_iff₀ hc₁]
      nlinarith
  constructor
  · have hlower_sq : (Real.sqrt c₁ / c₂ * ‖u‖) ^ 2 ≤ dualEnergyNorm A hA u ^ 2 := by
      rw [hsq, mul_pow, div_pow, Real.sq_sqrt hc₁.le]
      have h1 : ‖u‖ ^ 2 ≤ (c₂ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg u) hnorm_u_le 2
      have h2 : c₁ / c₂ ^ 2 * ‖u‖ ^ 2 ≤ c₁ * ‖x‖ ^ 2 := by
        calc
          c₁ / c₂ ^ 2 * ‖u‖ ^ 2 ≤ c₁ / c₂ ^ 2 * (c₂ * ‖x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = c₁ * ‖x‖ ^ 2 := by field_simp [hc₂.ne']
      exact h2.trans hcoer_x
    nlinarith [dualEnergyNorm_nonneg A hA u, show 0 ≤ Real.sqrt c₁ / c₂ * ‖u‖ by positivity]
  · have hupper_sq : dualEnergyNorm A hA u ^ 2 ≤ (1 / Real.sqrt c₁ * ‖u‖) ^ 2 := by
      rw [hsq, mul_pow, div_pow, one_pow, Real.sq_sqrt hc₁.le]
      calc
        A x x ≤ ‖u‖ * ‖x‖ := hle_upper
        _ ≤ ‖u‖ * (‖u‖ / c₁) := mul_le_mul_of_nonneg_left hx_le (norm_nonneg u)
        _ = 1 / c₁ * ‖u‖ ^ 2 := by ring
    nlinarith [dualEnergyNorm_nonneg A hA u, show 0 ≤ 1 / Real.sqrt c₁ * ‖u‖ by positivity]

end DualEnergy

section ReducedOperator

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The reduced state operator `S = B* A⁻¹ B : Y →L[ℝ] StrongDual ℝ Y`
(Section 2.1 of `LLSY2024MCRF.tex`). -/
def reducedOperator (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (B : Y →L[ℝ] StrongDual ℝ X) : Y →L[ℝ] StrongDual ℝ Y :=
  B.flip.comp (hA.solutionOfFunctional.comp B)

/-- Definitional formula for `reducedOperator`: `⟨S y, z⟩ = ⟨B z, A⁻¹ (B y)⟩`. -/
@[simp]
theorem reducedOperator_apply (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (B : Y →L[ℝ] StrongDual ℝ X) (y z : Y) :
    reducedOperator A hA B y z = B z (hA.solutionOfFunctional (B y)) := by
  rfl

/-- `S = B* A⁻¹ B` is symmetric whenever `A` is symmetric. -/
theorem reducedOperator_symm {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A)
    (hAsym : ∀ x₁ x₂ : X, A x₁ x₂ = A x₂ x₁) (B : Y →L[ℝ] StrongDual ℝ X) (y z : Y) :
    reducedOperator A hA B y z = reducedOperator A hA B z y := by
  simp only [reducedOperator_apply]
  rw [← hA.apply_solutionOfFunctional_eq (B z) (hA.solutionOfFunctional (B y)),
    hAsym, hA.apply_solutionOfFunctional_eq (B y) (hA.solutionOfFunctional (B z))]

/-- Norm identity Eq. (2.4): `‖y‖_S² = ‖B y‖_{A⁻¹}²`. -/
theorem reducedOperator_self_eq_dualEnergyNorm_sq (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (B : Y →L[ℝ] StrongDual ℝ X) (y : Y) :
    reducedOperator A hA B y y = dualEnergyNorm A hA (B y) ^ 2 := by
  rw [reducedOperator_apply, dualEnergyNorm_sq]

/-- Norm identity Eq. (2.4): `‖y‖_S = ‖B y‖_{A⁻¹}`. -/
theorem energyNorm_reducedOperator_eq_dualEnergyNorm (A : X →L[ℝ] StrongDual ℝ X)
    (hA : IsCoercive A) (B : Y →L[ℝ] StrongDual ℝ X) (y : Y) :
    energyNorm (reducedOperator A hA B) y = dualEnergyNorm A hA (B y) := by
  rw [energyNorm_def, reducedOperator_apply, dualEnergyNorm_def]

/-- Exact ellipticity constant of `S = B* A⁻¹ B` (Section 2.1, L848–853):
`c₁^S = c₁^A * (c₁^B / c₂^A)²`. -/
theorem reducedOperator_coercive_bound {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A)
    {B : Y →L[ℝ] StrongDual ℝ X} {c₁A c₂A c₁B : ℝ}
    (hc₁A : 0 < c₁A) (hc₂A : 0 < c₂A) (hc₁B : 0 ≤ c₁B)
    (hA_coer : ∀ x : X, c₁A * ‖x‖ ^ 2 ≤ A x x)
    (hA_bdd : ∀ x : X, ‖A x‖ ≤ c₂A * ‖x‖)
    (hB_infSup : ∀ y : Y, c₁B * ‖y‖ ≤ ‖B y‖) (y : Y) :
    c₁A * (c₁B / c₂A) ^ 2 * ‖y‖ ^ 2 ≤ reducedOperator A hA B y y := by
  set x := hA.solutionOfFunctional (B y)
  have hAx : A x = B y := by
    ext v
    exact hA.apply_solutionOfFunctional_eq (B y) v
  have h1 : c₁B * ‖y‖ ≤ c₂A * ‖x‖ := (hB_infSup y).trans (hAx ▸ hA_bdd x)
  have h2 : (c₁B / c₂A) * ‖y‖ ≤ ‖x‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂A]
    linarith
  have h3 : ((c₁B / c₂A) * ‖y‖) ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  calc
    c₁A * (c₁B / c₂A) ^ 2 * ‖y‖ ^ 2 = c₁A * ((c₁B / c₂A) * ‖y‖) ^ 2 := by ring
    _ ≤ c₁A * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hc₁A.le
    _ ≤ A x x := hA_coer x
    _ = reducedOperator A hA B y y := by
      rw [reducedOperator_apply, apply_solutionOfFunctional_self_eq]

/-- Exact boundedness constant of `S = B* A⁻¹ B` (Section 2.1, L850–853):
`‖S y‖ ≤ ((c₂^B)² / c₁^A) * ‖y‖`. -/
theorem norm_reducedOperator_le {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A)
    {B : Y →L[ℝ] StrongDual ℝ X} {c₁A c₂B : ℝ}
    (hc₁A : 0 < c₁A) (hc₂B : 0 ≤ c₂B)
    (hA_coer : ∀ x : X, c₁A * ‖x‖ ^ 2 ≤ A x x)
    (hB_bdd : ∀ y : Y, ‖B y‖ ≤ c₂B * ‖y‖) (y : Y) :
    ‖reducedOperator A hA B y‖ ≤ (c₂B ^ 2 / c₁A) * ‖y‖ := by
  set x := hA.solutionOfFunctional (B y)
  have hx_le : ‖x‖ ≤ (c₂B / c₁A) * ‖y‖ := by
    have hcoer := hA_coer x
    have hle : A x x ≤ ‖B y‖ * ‖x‖ := by
      rw [← apply_solutionOfFunctional_self_eq]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (B y).le_opNorm x)
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0]; positivity
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hcx : c₁A * ‖x‖ ≤ ‖B y‖ := by nlinarith
      have hcx2 : c₁A * ‖x‖ ≤ c₂B * ‖y‖ := hcx.trans (hB_bdd y)
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁A]
      linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [reducedOperator_apply]
  calc
    ‖B z x‖ ≤ ‖B z‖ * ‖x‖ := (B z).le_opNorm x
    _ ≤ (c₂B * ‖z‖) * ((c₂B / c₁A) * ‖y‖) :=
      mul_le_mul (hB_bdd z) hx_le (norm_nonneg x) (by positivity)
    _ = (c₂B ^ 2 / c₁A) * ‖y‖ * ‖z‖ := by ring

/-- `S = B* A⁻¹ B` is coercive whenever `A` is coercive and `B` satisfies an inf-sup condition. -/
theorem isCoercive_reducedOperator {A : X →L[ℝ] StrongDual ℝ X} (hA : IsCoercive A)
    {B : Y →L[ℝ] StrongDual ℝ X} {c₁B : ℝ} (hB : B.SatisfiesInfSupWith c₁B) :
    IsCoercive (reducedOperator A hA B) := by
  have ⟨c₁A, hc₁A, hA_coer⟩ := hA
  have hA_coer' : ∀ x : X, c₁A * ‖x‖ ^ 2 ≤ A x x := fun x ↦ by
    simpa [sq, mul_assoc] using hA_coer x
  have hc₂A : 0 < ‖A‖ + 1 := by positivity
  refine ⟨c₁A * (c₁B / (‖A‖ + 1)) ^ 2, by have := hB.pos; positivity, fun y ↦ ?_⟩
  have h := reducedOperator_coercive_bound hA hc₁A hc₂A hB.pos.le hA_coer'
    (fun x ↦ (A.le_opNorm x).trans (by nlinarith [norm_nonneg x])) hB.mul_norm_le y
  simpa only [sq, mul_assoc] using h

end ReducedOperator

section AdjointInverse

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Continuous inverse `(B*)⁻¹ : StrongDual ℝ Y →L[ℝ] X` of the adjoint operator `B* = B.flip`
when `B : Y →L[ℝ] StrongDual ℝ X` is a boundedly invertible operator (inf-sup + adjoint
nondegenerate). For every `f : StrongDual ℝ Y`, `x = adjointInv B hβ hnd f` is the unique element
of `X` satisfying `B y x = f y` for all `y : Y`. -/
def adjointInv (B : Y →L[ℝ] StrongDual ℝ X) {β : ℝ} (hβ : B.SatisfiesInfSupWith β)
    (hnd : B.IsAdjointNondegenerate) : StrongDual ℝ Y →L[ℝ] X :=
  let e := B.necasBabuskaEquiv hβ hnd
  let bidualMap : StrongDual ℝ Y →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    (ContinuousLinearMap.compL ℝ (StrongDual ℝ X) Y ℝ).flip e.symm.toContinuousLinearMap
  let rieszDual : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] X :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) ℝ).flip
        (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap)
  rieszDual.comp bidualMap

/-- Defining adjoint equation `B y ((B*)⁻¹ f) = f y` for all `y : Y`. -/
@[simp]
theorem apply_adjointInv (B : Y →L[ℝ] StrongDual ℝ X) {β : ℝ} (hβ : B.SatisfiesInfSupWith β)
    (hnd : B.IsAdjointNondegenerate) (f : StrongDual ℝ Y) (y : Y) :
    B y (adjointInv B hβ hnd f) = f y := by
  let e := B.necasBabuskaEquiv hβ hnd
  have hcomp : ∀ u : StrongDual ℝ X,
      u (adjointInv B hβ hnd f) = f (e.symm u) := fun u ↦ by
    set x₀ : X := (InnerProductSpace.toDual ℝ X).symm u
    have hu : u = InnerProductSpace.toDual ℝ X x₀ := by simp [x₀]
    rw [hu]
    change (InnerProductSpace.toDual ℝ X x₀)
      ((InnerProductSpace.toDual ℝ X).symm
        (((ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) ℝ).flip
          (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap)
            (((ContinuousLinearMap.compL ℝ (StrongDual ℝ X) Y ℝ).flip
              e.symm.toContinuousLinearMap) f))) = _
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    simp [x₀]
  have hy : B y = e y := (B.necasBabuskaEquiv_apply hβ hnd y).symm
  rw [hcomp (B y), hy, e.symm_apply_apply]

/-- Uniqueness of the adjoint solution: if `B y x = f y` for all `y : Y`, then
`x = adjointInv B hβ hnd f`. -/
theorem eq_adjointInv (B : Y →L[ℝ] StrongDual ℝ X) {β : ℝ} (hβ : B.SatisfiesInfSupWith β)
    (hnd : B.IsAdjointNondegenerate) {f : StrongDual ℝ Y} {x : X}
    (hx : ∀ y : Y, B y x = f y) :
    x = adjointInv B hβ hnd f := by
  have hzero : ∀ y : Y, B y (x - adjointInv B hβ hnd f) = 0 := fun y ↦ by
    rw [map_sub, hx y, apply_adjointInv, sub_self]
  exact sub_eq_zero.mp ((ContinuousLinearMap.isAdjointNondegenerate_iff.mp hnd) _ hzero)

end AdjointInverse

section CostFunctionals

variable {X H_Y Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H_Y] [NormedSpace ℝ H_Y]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The abstract tracking-type cost functional Eq. (2.1):
`J(y, u) = (1/2) ‖ι_Y y - yBar‖_{H_Y}² + (1/2) ρ ‖u‖_{A⁻¹}²`. -/
def abstractCost (ι_Y : Y →L[ℝ] H_Y) (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (ρ : ℝ) (yBar : H_Y) (y : Y) (u : StrongDual ℝ X) : ℝ :=
  (1 / 2 : ℝ) * ‖ι_Y y - yBar‖ ^ 2 + (1 / 2 : ℝ) * ρ * dualEnergyNorm A hA u ^ 2

/-- Definitional unfolding of `abstractCost`. -/
theorem abstractCost_def (ι_Y : Y →L[ℝ] H_Y) (A : X →L[ℝ] StrongDual ℝ X) (hA : IsCoercive A)
    (ρ : ℝ) (yBar : H_Y) (y : Y) (u : StrongDual ℝ X) :
    abstractCost ι_Y A hA ρ yBar y u =
      (1 / 2 : ℝ) * ‖ι_Y y - yBar‖ ^ 2 + (1 / 2 : ℝ) * ρ * dualEnergyNorm A hA u ^ 2 := by
  rfl

/-- The reduced state-based cost functional Eq. (2.6):
`J̌(y) = (1/2) ‖ι_Y y - yBar‖_{H_Y}² + (1/2) ρ ‖y‖_D²`. -/
def reducedCost (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (ρ : ℝ) (yBar : H_Y) (y : Y) : ℝ :=
  (1 / 2 : ℝ) * ‖ι_Y y - yBar‖ ^ 2 + (1 / 2 : ℝ) * ρ * energyNorm D y ^ 2

/-- Definitional unfolding of `reducedCost`. -/
theorem reducedCost_def (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (ρ : ℝ) (yBar : H_Y) (y : Y) :
    reducedCost ι_Y D ρ yBar y =
      (1 / 2 : ℝ) * ‖ι_Y y - yBar‖ ^ 2 + (1 / 2 : ℝ) * ρ * energyNorm D y ^ 2 := by
  rfl

/-- Along the state equation `B y = u`, `abstractCost` coincides with `reducedCost` for
`D = reducedOperator A hA B`. -/
theorem abstractCost_eq_reducedCost (ι_Y : Y →L[ℝ] H_Y) (A : X →L[ℝ] StrongDual ℝ X)
    (hA : IsCoercive A) (B : Y →L[ℝ] StrongDual ℝ X) (ρ : ℝ) (yBar : H_Y) (y : Y) :
    abstractCost ι_Y A hA ρ yBar y (B y) =
      reducedCost ι_Y (reducedOperator A hA B) ρ yBar y := by
  rw [abstractCost_def, reducedCost_def, energyNorm_reducedOperator_eq_dualEnergyNorm]

end CostFunctionals

section StateVariationalProblem

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The state-based regularized bilinear form
`a_ρ(u, v) = ⟨ι_Y u, ι_Y v⟩_{H_Y} + ρ ⟨D u, v⟩_{Y*, Y}` from Eq. (2.7).
-/
def regularizedBilin (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y) (ρ : ℝ) :
    Y →L[ℝ] StrongDual ℝ Y :=
  ι_Y.gelfandDual.comp ι_Y + ρ • D

/-- Evaluation formula for `regularizedBilin`. -/
@[simp]
theorem regularizedBilin_apply (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y) (ρ : ℝ)
    (u v : Y) :
    regularizedBilin ι_Y D ρ u v = ⟪ι_Y u, ι_Y v⟫_ℝ + ρ * D u v := by
  simp [regularizedBilin]

/-- Diagonal formula `a_ρ(u, u) = ‖ι_Y u‖² + ρ ‖u‖_D²` for positive semidefinite `D`. -/
theorem regularizedBilin_self (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hpos : ∀ y : Y, 0 ≤ D y y) (ρ : ℝ) (u : Y) :
    regularizedBilin ι_Y D ρ u u = ‖ι_Y u‖ ^ 2 + ρ * energyNorm D u ^ 2 := by
  rw [regularizedBilin_apply, real_inner_self_eq_norm_sq, energyNorm_sq hpos u]

/-- Symmetry of `regularizedBilin` when `D` is symmetric. -/
theorem regularizedBilin_symm (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (ρ : ℝ) (u v : Y) :
    regularizedBilin ι_Y D ρ u v = regularizedBilin ι_Y D ρ v u := by
  simp only [regularizedBilin_apply, real_inner_comm, hDsym u v]

/-- Coercivity of `regularizedBilin` for `ρ > 0` and coercive `D`. -/
theorem isCoercive_regularizedBilin (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) {ρ : ℝ} (hρ : 0 < ρ) :
    IsCoercive (regularizedBilin ι_Y D ρ) := by
  obtain ⟨C, hC, hle⟩ := hD
  refine ⟨ρ * C, mul_pos hρ hC, fun u ↦ ?_⟩
  rw [regularizedBilin_apply, real_inner_self_eq_norm_sq]
  have h1 : ρ * (C * ‖u‖ * ‖u‖) ≤ ρ * D u u := mul_le_mul_of_nonneg_left (hle u) hρ.le
  nlinarith [sq_nonneg ‖ι_Y u‖]

/-- Quadratic expansion of the reduced cost functional around any `y_ρ ∈ Y`:
`J̌(y) - J̌(y_ρ) = a_ρ(y_ρ, y - y_ρ) - ⟨yBar, ι_Y(y - y_ρ)⟩ + (1/2) a_ρ(y - y_ρ, y - y_ρ)`. -/
theorem reducedCost_sub_eq (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (hDpos : ∀ u : Y, 0 ≤ D u u)
    (ρ : ℝ) (yBar : H_Y) (y_ρ y : Y) :
    reducedCost ι_Y D ρ yBar y - reducedCost ι_Y D ρ yBar y_ρ =
      (⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ + ρ * D y_ρ (y - y_ρ) - ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ) +
        (1 / 2 : ℝ) * (‖ι_Y (y - y_ρ)‖ ^ 2 + ρ * energyNorm D (y - y_ρ) ^ 2) := by
  simp only [reducedCost_def, energyNorm_sq hDpos]
  have hnorm : ‖ι_Y y - yBar‖ ^ 2 - ‖ι_Y y_ρ - yBar‖ ^ 2 =
      2 * ⟪ι_Y y_ρ - yBar, ι_Y (y - y_ρ)⟫_ℝ + ‖ι_Y (y - y_ρ)‖ ^ 2 := by
    have hsplit : ι_Y y - yBar = (ι_Y y_ρ - yBar) + ι_Y (y - y_ρ) := by
      rw [map_sub]; abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hDexp : D y y - D y_ρ y_ρ = 2 * D y_ρ (y - y_ρ) + D (y - y_ρ) (y - y_ρ) := by
    have hsplit : y = y_ρ + (y - y_ρ) := by abel
    conv_lhs => rw [hsplit]
    have h := symm_quad_add_smul hDsym y_ρ (y - y_ρ) 1
    simp only [one_smul, mul_one, one_pow] at h
    linarith
  have hinner : ⟪ι_Y y_ρ - yBar, ι_Y (y - y_ρ)⟫_ℝ =
      ⟪ι_Y y_ρ, ι_Y (y - y_ρ)⟫_ℝ - ⟪yBar, ι_Y (y - y_ρ)⟫_ℝ :=
    inner_sub_left _ _ _
  have hDscaled : (1 / 2 : ℝ) * ρ * D y y - (1 / 2 : ℝ) * ρ * D y_ρ y_ρ =
      ρ * D y_ρ (y - y_ρ) + (1 / 2 : ℝ) * ρ * D (y - y_ρ) (y - y_ρ) := by
    calc
      (1 / 2 : ℝ) * ρ * D y y - (1 / 2 : ℝ) * ρ * D y_ρ y_ρ =
          (1 / 2 : ℝ) * ρ * (D y y - D y_ρ y_ρ) := by ring
      _ = (1 / 2 : ℝ) * ρ * (2 * D y_ρ (y - y_ρ) + D (y - y_ρ) (y - y_ρ)) := by rw [hDexp]
      _ = ρ * D y_ρ (y - y_ρ) + (1 / 2 : ℝ) * ρ * D (y - y_ρ) (y - y_ρ) := by ring
  linarith

/-- Characterization of the unconstrained minimizer of `reducedCost`
Eq. (2.6): `y_ρ` minimizes `J̌` over `Y` iff `y_ρ` solves
Eq. (2.7). -/
theorem isMinOn_reducedCost_iff_vf (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hDsym : ∀ u v : Y, D u v = D v u) (hDpos : ∀ u : Y, 0 ≤ D u u)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (yBar : H_Y) (y_ρ : Y) :
    (∀ y : Y, reducedCost ι_Y D ρ yBar y_ρ ≤ reducedCost ι_Y D ρ yBar y) ↔
      ∀ y : Y, ⟪ι_Y y_ρ, ι_Y y⟫_ℝ + ρ * D y_ρ y = ⟪yBar, ι_Y y⟫_ℝ := by
  constructor
  · intro hmin y
    have hineq : ∀ t : ℝ, 0 ≤ t * (⟪ι_Y y_ρ, ι_Y y⟫_ℝ + ρ * D y_ρ y - ⟪yBar, ι_Y y⟫_ℝ) +
        (1 / 2 : ℝ) * t ^ 2 * (‖ι_Y y‖ ^ 2 + ρ * energyNorm D y ^ 2) := fun t ↦ by
      have h := sub_nonneg.mpr (hmin (y_ρ + t • y))
      rw [reducedCost_sub_eq ι_Y hDsym hDpos ρ yBar y_ρ (y_ρ + t • y)] at h
      have hsub : y_ρ + t • y - y_ρ = t • y := by abel
      rw [hsub, map_smul, inner_smul_right, inner_smul_right, map_smul, smul_eq_mul,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, energyNorm_smul, mul_pow, sq_abs] at h
      linarith
    set b := ⟪ι_Y y_ρ, ι_Y y⟫_ℝ + ρ * D y_ρ y - ⟪yBar, ι_Y y⟫_ℝ
    set a := ‖ι_Y y‖ ^ 2 + ρ * energyNorm D y ^ 2
    have ha : 0 ≤ a := by positivity
    have hb0 : b = 0 := by
      by_contra hne
      have h := hineq (-(b / (a + 1)))
      have hapos : 0 < a + 1 := by linarith
      have hcalc : -(b / (a + 1)) * b + (1 / 2 : ℝ) * (-(b / (a + 1))) ^ 2 * a =
          -(b ^ 2 * (a + 2) / (2 * (a + 1) ^ 2)) := by
        field_simp [hapos.ne']
        ring
      rw [hcalc] at h
      have hpos_num : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
      have hpos_den : 0 < 2 * (a + 1) ^ 2 := by positivity
      linarith [div_pos hpos_num hpos_den]
    linarith
  · intro hvf y
    have h := reducedCost_sub_eq ι_Y hDsym hDpos ρ yBar y_ρ y
    have hv := hvf (y - y_ρ)
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (‖ι_Y (y - y_ρ)‖ ^ 2 + ρ * energyNorm D (y - y_ρ) ^ 2) := by
      positivity
    linarith

/-- The unique discrete Galerkin state solution `y_{ρh} ∈ Y_h` of
Eq. (2.12) for a complete (e.g. finite-dimensional) subspace `Y_h ≤ Y`,
as a continuous linear map `H_Y →L[ℝ] Y_h`. -/
def galerkinStateSolution (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] :
    H_Y →L[ℝ] Y_h :=
  ((isCoercive_regularizedBilin ι_Y hD hρ).galerkinSolution Y_h).comp ι_Y.gelfandDual

/-- Definitional unfolding of `galerkinStateSolution`. -/
theorem galerkinStateSolution_def (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (yBar : H_Y) :
    galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar =
      (isCoercive_regularizedBilin ι_Y hD hρ).galerkinSolution Y_h (ι_Y.gelfandDual yBar) := by
  rfl

/-- Galerkin variational identity Eq. (2.12) satisfied by
`galerkinStateSolution`. -/
theorem galerkinStateSolution_vf (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (yBar : H_Y) {y_h : Y} (hy_h : y_h ∈ Y_h) :
    ⟪ι_Y (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y), ι_Y y_h⟫_ℝ +
      ρ * D (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) y_h = ⟪yBar, ι_Y y_h⟫_ℝ := by
  have h := (isCoercive_regularizedBilin ι_Y hD hρ).apply_galerkinSolution_eq
    Y_h (ι_Y.gelfandDual yBar) hy_h
  rw [galerkinStateSolution_def]
  simpa only [regularizedBilin_apply, ContinuousLinearMap.gelfandDual_apply] using h

/-- Uniqueness of the discrete Galerkin state solution Eq. (2.12). -/
theorem eq_galerkinStateSolution (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    {yBar : H_Y} {y_h : Y_h}
    (hvf : ∀ v ∈ Y_h, ⟪ι_Y (y_h : Y), ι_Y v⟫_ℝ + ρ * D (y_h : Y) v = ⟪yBar, ι_Y v⟫_ℝ) :
    y_h = galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar :=
  (isCoercive_regularizedBilin ι_Y hD hρ).eq_galerkinSolution Y_h (fun v hv ↦ by
    rw [regularizedBilin_apply]
    exact (hvf v hv).trans (ContinuousLinearMap.gelfandDual_apply ι_Y yBar v).symm)

/-- Existence and uniqueness for the Galerkin variational problem
Eq. (2.12). -/
theorem existsUnique_galerkinStateSolution (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (yBar : H_Y) :
    ∃! y_h : Y_h, ∀ v ∈ Y_h, ⟪ι_Y (y_h : Y), ι_Y v⟫_ℝ + ρ * D (y_h : Y) v = ⟪yBar, ι_Y v⟫_ℝ :=
  ⟨galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar,
    fun _ hv ↦ galerkinStateSolution_vf ι_Y D hD ρ hρ Y_h yBar hv,
    fun _ hy ↦ eq_galerkinStateSolution ι_Y D hD ρ hρ Y_h hy⟩

variable [CompleteSpace Y]

/-- The unique continuous state solution `y_ρ ∈ Y` of the unconstrained variational formulation
Eq. (2.7) as a continuous linear map of the target `yBar ∈ H_Y`. -/
def stateSolution (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) : H_Y →L[ℝ] Y :=
  (isCoercive_regularizedBilin ι_Y hD hρ).solutionOfFunctional.comp ι_Y.gelfandDual

/-- Definitional unfolding of `stateSolution`. -/
theorem stateSolution_def (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (yBar : H_Y) :
    stateSolution ι_Y D hD ρ hρ yBar =
      (isCoercive_regularizedBilin ι_Y hD hρ).solutionOfFunctional (ι_Y.gelfandDual yBar) := by
  rfl

/-- Variational identity Eq. (2.7) satisfied by `stateSolution`:
`⟨ι_Y y_ρ, ι_Y y⟩_{H_Y} + ρ ⟨D y_ρ, y⟩_{Y*, Y} = ⟨yBar, ι_Y y⟩_{H_Y}` for all `y ∈ Y`. -/
theorem stateSolution_vf (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (yBar : H_Y) (y : Y) :
    ⟪ι_Y (stateSolution ι_Y D hD ρ hρ yBar), ι_Y y⟫_ℝ +
      ρ * D (stateSolution ι_Y D hD ρ hρ yBar) y = ⟪yBar, ι_Y y⟫_ℝ := by
  have h := (isCoercive_regularizedBilin ι_Y hD hρ).apply_solutionOfFunctional_eq
    (ι_Y.gelfandDual yBar) y
  rw [stateSolution_def]
  simpa only [regularizedBilin_apply, ContinuousLinearMap.gelfandDual_apply] using h

/-- Uniqueness of the solution to Eq. (2.7). -/
theorem eq_stateSolution (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) {yBar : H_Y} {y_ρ : Y}
    (hvf : ∀ y : Y, ⟪ι_Y y_ρ, ι_Y y⟫_ℝ + ρ * D y_ρ y = ⟪yBar, ι_Y y⟫_ℝ) :
    y_ρ = stateSolution ι_Y D hD ρ hρ yBar :=
  (isCoercive_regularizedBilin ι_Y hD hρ).eq_solutionOfFunctional (fun y ↦ by
    rw [regularizedBilin_apply]
    exact (hvf y).trans (ContinuousLinearMap.gelfandDual_apply ι_Y yBar y).symm)

/-- Existence and uniqueness for Eq. (2.7). -/
theorem existsUnique_stateSolution (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (yBar : H_Y) :
    ∃! y_ρ : Y, ∀ y : Y, ⟪ι_Y y_ρ, ι_Y y⟫_ℝ + ρ * D y_ρ y = ⟪yBar, ι_Y y⟫_ℝ :=
  ⟨stateSolution ι_Y D hD ρ hρ yBar, stateSolution_vf ι_Y D hD ρ hρ yBar,
    fun _ hy ↦ eq_stateSolution ι_Y D hD ρ hρ hy⟩

/-- Regularity equation Eq. (2.5):
`D y_ρ = ρ⁻¹ (yBar - ι_Y y_ρ)` in `Y*` (via the Gelfand embedding `H_Y ↪ Y*`). -/
theorem operator_stateSolution_eq_gelfandDual (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (yBar : H_Y) :
    D (stateSolution ι_Y D hD ρ hρ yBar) =
      ι_Y.gelfandDual (ρ⁻¹ • (yBar - ι_Y (stateSolution ι_Y D hD ρ hρ yBar))) := by
  ext y
  have hvf := stateSolution_vf ι_Y D hD ρ hρ yBar y
  simp only [ContinuousLinearMap.gelfandDual_apply, inner_smul_left, inner_sub_left,
    RCLike.conj_to_real]
  field_simp [hρ.ne']
  linarith

/-- The unique state solution `stateSolution` minimizes `reducedCost` over `Y`. -/
theorem stateSolution_isMin_reducedCost (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y}
    (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ : ℝ} (hρ : 0 < ρ) (yBar : H_Y) (y : Y) :
    reducedCost ι_Y D ρ yBar (stateSolution ι_Y D hD ρ hρ yBar) ≤
      reducedCost ι_Y D ρ yBar y :=
  (isMinOn_reducedCost_iff_vf ι_Y hDsym hD.apply_self_nonneg hρ.le yBar _).mpr
    (stateSolution_vf ι_Y D hD ρ hρ yBar) y

/-- Identification of `galerkinStateSolution` with the `a_ρ`-Galerkin projection of
`stateSolution`. -/
theorem coe_galerkinStateSolution_eq_galerkinProjector (ι_Y : Y →L[ℝ] H_Y)
    (D : Y →L[ℝ] StrongDual ℝ Y) (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (yBar : H_Y) :
    (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) =
      (isCoercive_regularizedBilin ι_Y hD hρ).galerkinProjector Y_h
        (stateSolution ι_Y D hD ρ hρ yBar) :=
  (isCoercive_regularizedBilin ι_Y hD hρ).coe_galerkinSolution_eq_galerkinProjector
    Y_h (ι_Y.gelfandDual yBar)

/-- Galerkin orthogonality between `stateSolution` and `galerkinStateSolution`. -/
theorem galerkin_orthogonality (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (yBar : H_Y) {v : Y} (hv : v ∈ Y_h) :
    ⟪ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)), ι_Y v⟫_ℝ +
      ρ * D (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) v = 0 := by
  have h1 := stateSolution_vf ι_Y D hD ρ hρ yBar v
  have h2 := galerkinStateSolution_vf ι_Y D hD ρ hρ Y_h yBar hv
  simp only [map_sub, inner_sub_left, sub_apply]
  linarith

end StateVariationalProblem

section GelfandInterpolationCouple

variable {H_Y Y : Type*}
  [NormedAddCommGroup H_Y] [NormedSpace ℝ H_Y]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The canonical compatible couple `(H_Y, Y)` embedded in `H_Y` via `(id, ι_Y)`, used to form
real Hilbert interpolation spaces `[H_Y, Y]_{|s} = (H_Y, Y)_{s, 2}` via
`TauCeti.CompatibleCouple.KMethodSpace`. -/
def gelfandCouple (ι_Y : Y →L[ℝ] H_Y) (hι : Function.Injective ι_Y) :
    TauCeti.CompatibleCouple ℝ H_Y Y H_Y where
  embed₀ := ContinuousLinearMap.id ℝ H_Y
  embed₁ := ι_Y
  embed₀_injective := Function.injective_id
  embed₁_injective := hι

/-- The first embedding of `gelfandCouple` is the identity on `H_Y`. -/
@[simp]
theorem gelfandCouple_embed₀ (ι_Y : Y →L[ℝ] H_Y) (hι : Function.Injective ι_Y) :
    (gelfandCouple ι_Y hι).embed₀ = ContinuousLinearMap.id ℝ H_Y := by
  rfl

/-- The second embedding of `gelfandCouple` is `ι_Y`. -/
@[simp]
theorem gelfandCouple_embed₁ (ι_Y : Y →L[ℝ] H_Y) (hι : Function.Injective ι_Y) :
    (gelfandCouple ι_Y hι).embed₁ = ι_Y := by
  rfl

/-- Lifting a bounded linear error operator `E : H_Y →L[ℝ] H_Y` to the real interpolation space
`(gelfandCouple ι_Y hι).KMethodSpace s q`: if `‖E y‖ ≤ M₀ ‖y‖` on `H_Y` and
`‖E (ι_Y y)‖ ≤ M₁ ‖y‖` on `Y`, then `‖E (sumSpaceEmbed u)‖_{H_Y}` satisfies the interpolated bound
`≤ (kMethodConst s q).toReal⁻¹ * M₀^(1-s) * M₁^s * ‖u‖_{KMethodSpace}`. -/
theorem norm_apply_sumSpaceEmbed_le_of_kMethod {ι_Y : Y →L[ℝ] H_Y} (hι : Function.Injective ι_Y)
    {s : ℝ} {q : ENNReal} [Fact (1 ≤ q)] (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (E : H_Y →L[ℝ] H_Y) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ y : H_Y, ‖E y‖ ≤ M₀ * ‖y‖) (h₁ : ∀ y : Y, ‖E (ι_Y y)‖ ≤ M₁ * ‖y‖)
    (u : (gelfandCouple ι_Y hι).KMethodSpace s q) :
    ‖E ((gelfandCouple ι_Y hι).sumSpaceEmbed
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u))‖ ≤
      (TauCeti.CompatibleCouple.kMethodConst s q).toReal⁻¹ * M₀ ^ (1 - s) * M₁ ^ s * ‖u‖ := by
  have hq : q ≠ 0 := by
    have h1 : (1 : ENNReal) ≤ q := Fact.out
    exact (zero_lt_one.trans_le h1).ne'
  let C := gelfandCouple ι_Y hι
  let R := TauCeti.CompatibleCouple.refl ℝ H_Y
  let T : C.SumSpace →ₗ[ℝ] R.SumSpace :=
    (R.fstToSum.comp (E.comp C.sumSpaceEmbed)).toLinearMap
  have hT₀ : ∀ x : H_Y, T (C.fstToSum x) = R.fstToSum (E x) := fun x ↦ by
    simp [T, C]
  have hT₁ : ∀ x : Y, T (C.sndToSum x) = R.sndToSum ((E.comp ι_Y) x) := fun x ↦ by
    have hsum : R.sumSpaceEmbed (R.fstToSum (E (ι_Y x))) =
        R.sumSpaceEmbed (R.sndToSum (E (ι_Y x))) := by
      simp [R]
    exact R.sumSpace_ext (by simpa [T, C] using hsum)
  have hmap := TauCeti.CompatibleCouple.KMethodSpace.norm_map_le
    (C := C) (D := R) (θ := s) (q := q) T (T₀ := E) (T₁ := E.comp ι_Y)
    hT₀ hT₁ hM₀ hM₁ h₀ h₁ u
  rw [TauCeti.CompatibleCouple.KMethodSpace.norm_refl,
    TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_map] at hmap
  have hnorm_eq : ‖T (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)‖ =
      ‖E (C.sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u))‖ := by
    rw [← TauCeti.CompatibleCouple.norm_refl_sumSpaceEmbed]
    simp [T, R]
  rw [hnorm_eq] at hmap
  have hkpos : 0 < (TauCeti.CompatibleCouple.kMethodConst s q).toReal :=
    ENNReal.toReal_pos (TauCeti.CompatibleCouple.kMethodConst_ne_zero s hq)
      (TauCeti.CompatibleCouple.kMethodConst_lt_top hs q).ne
  rw [mul_assoc, mul_assoc, inv_mul_eq_div, le_div_iff₀' hkpos]
  linarith

end GelfandInterpolationCouple

end Papers.arxiv_2505_19062
