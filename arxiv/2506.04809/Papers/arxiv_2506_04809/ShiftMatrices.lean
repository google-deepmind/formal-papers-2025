module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Carley, "Numerical evaluation of
   the Kirchhoff-Helmholtz integral outside a sphere", arXiv:2506.04809,
   https://arxiv.org/abs/2506.04809, DOI: https://doi.org/10.1121/10.0039386. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2506_04809.AdvancedTime
public import Papers.arxiv_2506_04809.RotatedSphericalReduction

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gauss--Legendre Elevation Quadrature and Algorithm 4 Shift Matrices

Formalizes unweighted and $\cos\psi$-weighted $(M + 1)$-point Gauss--Legendre quadrature on
$[0, \pi]$ (`gaussLegendrePsi_poly_exact`, `gaussLegendreCosPsi_poly_exact`), Algorithm 4 matrices
(`alg4W`, `alg4V`, printed/repaired `paperAlg4WBar0`/`C`/`S`, `repairedAlg4WBar0`/`C`/`S`,
`paperAlg4VBar0`/`C`/`S`, `repairedAlg4VBar0`/`C`/`S`, `alg4VBar0`/`C`/`S`), and counterexamples
(`errata_alg4_static_source_counterexample`, `errata_alg4_matrix_static_counterexample`,
`errata_alg4_vbar_power_counterexample`) for `Manuscript.tex`.
-/

public section

noncomputable section

open Finset Matrix Quadrature
open scoped Polynomial Real

namespace Papers.arxiv_2506_04809

/-! ### Gauss--Legendre quadrature on $[0, \pi]$ (unweighted and $\cos\psi$-weighted) -/

/-- $(M + 1)$-point Gauss--Legendre quadrature node $\psi_i = \pi u_i \in [0, \pi]$. -/
@[expose] def gaussLegendrePsiNode (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  Real.pi * (Quadrature.gaussLegendreUnitRule M).nodes i
theorem gaussLegendrePsiNode_def (M : ℕ) (i : Fin (M + 1)) :
    gaussLegendrePsiNode M i = Real.pi * (Quadrature.gaussLegendreUnitRule M).nodes i := rfl

/-- $(M + 1)$-point Gauss--Legendre quadrature weight $w_i^{(\psi)} = \pi w_i^{\mathrm{unit}}$. -/
@[expose] def gaussLegendrePsiWeight (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  Real.pi * (Quadrature.gaussLegendreUnitRule M).weights i
theorem gaussLegendrePsiWeight_def (M : ℕ) (i : Fin (M + 1)) :
    gaussLegendrePsiWeight M i = Real.pi * (Quadrature.gaussLegendreUnitRule M).weights i := rfl

/-- Strict positivity of every Gauss--Legendre quadrature weight on $[0, \pi]$. -/
theorem gaussLegendrePsiWeight_pos (M : ℕ) (i : Fin (M + 1)) : 0 < gaussLegendrePsiWeight M i :=
  mul_pos Real.pi_pos (Quadrature.isPositive_gaussLegendreUnitRule M i)

/-- The Gauss--Legendre weights on $[0, \pi]$ sum to $\pi$. -/
theorem sum_gaussLegendrePsiWeight_eq_pi (M : ℕ) :
    ∑ i : Fin (M + 1), gaussLegendrePsiWeight M i = Real.pi := by
  simp only [gaussLegendrePsiWeight_def, ← Finset.mul_sum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights, mul_one]

/-- Exactness of $(M + 1)$-point Gauss--Legendre quadrature on $[0, \pi]$ up to degree $2M + 1$. -/
theorem gaussLegendrePsi_poly_exact (M : ℕ) {P : ℝ[X]} (hdeg : P.natDegree ≤ 2 * M + 1) :
    ∑ i : Fin (M + 1), gaussLegendrePsiWeight M i * P.eval (gaussLegendrePsiNode M i) =
      ∫ ψ in (0 : ℝ)..Real.pi, P.eval ψ := by
  let Q : ℝ[X] := P.comp (Polynomial.C Real.pi * Polynomial.X)
  have hQdeg : Q.natDegree ≤ 2 * M + 1 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ Real.pi_ne_zero, mul_one]
    exact hdeg
  have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule M Q hQdeg
  simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul, Q, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hexact
  have hchange := intervalIntegral.integral_comp_mul_left (f := fun ψ ↦ P.eval ψ)
    Real.pi_ne_zero (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hchange
  calc ∑ i : Fin (M + 1), gaussLegendrePsiWeight M i * P.eval (gaussLegendrePsiNode M i)
      = Real.pi * ∑ i : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights i *
          P.eval (Real.pi * (Quadrature.gaussLegendreUnitRule M).nodes i) := by
          simp only [gaussLegendrePsiWeight_def, gaussLegendrePsiNode_def, Finset.mul_sum,
            mul_assoc]
    _ = Real.pi * ∫ u in (0 : ℝ)..1, P.eval (Real.pi * u) := congrArg (Real.pi * ·) hexact
    _ = ∫ ψ in (0 : ℝ)..Real.pi, P.eval ψ := by rw [hchange, mul_inv_cancel_left₀ Real.pi_ne_zero]

/-- $\cos\psi$-mapped $(M + 1)$-point Gauss--Legendre elevation node $\arccos(2u_i - 1)$. -/
@[expose] def gaussLegendreCosPsiNode (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  Real.arccos (2 * (Quadrature.gaussLegendreUnitRule M).nodes i - 1)
theorem gaussLegendreCosPsiNode_def (M : ℕ) (i : Fin (M + 1)) :
    gaussLegendreCosPsiNode M i =
      Real.arccos (2 * (Quadrature.gaussLegendreUnitRule M).nodes i - 1) := rfl

/-- $\cos\psi$-mapped $(M + 1)$-point Gauss--Legendre elevation weight $2 w_i^{\mathrm{unit}}$. -/
@[expose] def gaussLegendreCosPsiWeight (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule M).weights i
theorem gaussLegendreCosPsiWeight_def (M : ℕ) (i : Fin (M + 1)) :
    gaussLegendreCosPsiWeight M i = 2 * (Quadrature.gaussLegendreUnitRule M).weights i := rfl

/-- Cosine recovery $\cos \psi_i = 2 u_i - 1$ for `gaussLegendreCosPsiNode`. -/
theorem cos_gaussLegendreCosPsiNode (M : ℕ) (i : Fin (M + 1)) :
    Real.cos (gaussLegendreCosPsiNode M i) =
      2 * (Quadrature.gaussLegendreUnitRule M).nodes i - 1 := by
  have hu := Quadrature.gaussLegendreUnitNodes_mem_Ioo M i
  rw [← Quadrature.gaussLegendreUnitRule_nodes] at hu
  rw [gaussLegendreCosPsiNode_def]; exact Real.cos_arccos (by linarith [hu.1]) (by linarith [hu.2])

/-- Every $\cos\psi$-mapped Gauss--Legendre node lies in the open interval $(0, \pi)$. -/
theorem gaussLegendreCosPsiNode_mem_Ioo (M : ℕ) (i : Fin (M + 1)) :
    gaussLegendreCosPsiNode M i ∈ Set.Ioo 0 Real.pi := by
  have hu := Quadrature.gaussLegendreUnitNodes_mem_Ioo M i
  rw [← Quadrature.gaussLegendreUnitRule_nodes] at hu
  rw [gaussLegendreCosPsiNode_def]
  exact ⟨Real.arccos_pos.mpr (by linarith [hu.2]), Real.arccos_lt_pi.mpr (by linarith [hu.1])⟩

/-- Strict positivity of every $\cos\psi$-mapped Gauss--Legendre weight. -/
theorem gaussLegendreCosPsiWeight_pos (M : ℕ) (i : Fin (M + 1)) :
    0 < gaussLegendreCosPsiWeight M i :=
  mul_pos two_pos (Quadrature.isPositive_gaussLegendreUnitRule M i)

/-- The $\cos\psi$-mapped Gauss--Legendre weights sum to $2 = \int_0^\pi \sin\psi\,d\psi$. -/
theorem sum_gaussLegendreCosPsiWeight_eq_two (M : ℕ) :
    ∑ i : Fin (M + 1), gaussLegendreCosPsiWeight M i = 2 := by
  simp only [gaussLegendreCosPsiWeight_def, ← Finset.mul_sum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).sum_weights, mul_one]

private def polyAntideriv (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k / ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ (k + 1)

private theorem polyAntideriv_deriv (P : ℝ[X]) : (polyAntideriv P).derivative = P := by
  simp only [polyAntideriv, map_sum, Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [div_mul_cancel₀ _ (by positivity)]

/-- Exactness of $\cos\psi$-mapped $(M + 1)$-point Gauss--Legendre quadrature for
$\int_0^\pi P(\cos\psi)\sin\psi\,d\psi$ when $\deg P \le 2M + 1$. -/
theorem gaussLegendreCosPsi_poly_exact (M : ℕ) {P : ℝ[X]} (hdeg : P.natDegree ≤ 2 * M + 1) :
    ∑ i : Fin (M + 1),
        gaussLegendreCosPsiWeight M i * P.eval (Real.cos (gaussLegendreCosPsiNode M i)) =
      ∫ ψ in (0 : ℝ)..Real.pi, P.eval (Real.cos ψ) * Real.sin ψ := by
  let Q : ℝ[X] := P.comp (Polynomial.C 2 * Polynomial.X - 1)
  have hlin : (Polynomial.C 2 * Polynomial.X - (1 : ℝ[X])).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by rw [Polynomial.natDegree_C_mul_X _ two_ne_zero]) (by simp))
  have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule M Q
    (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans (by simpa using hdeg)))
  simp only [Quadrature.UnitRule.eval_apply, smul_eq_mul, Q, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at hexact
  let A : ℝ[X] := polyAntideriv P
  have hA : ∀ x : ℝ, HasDerivAt (fun t ↦ A.eval t) (P.eval x) x := fun x ↦ by
    have hAd : A.derivative = P := polyAntideriv_deriv P; rw [← hAd]; exact A.hasDerivAt x
  have hPcont : Continuous fun x : ℝ ↦ P.eval x :=
    continuous_iff_continuousAt.mpr fun x ↦ (P.hasDerivAt x).continuousAt
  have hI01 : ∫ u in (0 : ℝ)..1, 2 * P.eval (2 * u - 1) = A.eval 1 - A.eval (-1) := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ A.eval (2 * t - 1)) (2 * P.eval (2 * u - 1)) u := fun u _ ↦ by
      have hlin' : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 u := by
        have h := (hasDerivAt_const_mul (2 : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u).sub
          (hasDerivAt_const u (1 : ℝ))
        rwa [sub_zero] at h
      have hc := (hA (2 * u - 1)).comp u hlin'; rwa [mul_comm] at hc
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (hPcont.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable 0 1)).trans
      (by norm_num)
  have hIpi : ∫ ψ in (0 : ℝ)..Real.pi, P.eval (Real.cos ψ) * Real.sin ψ =
      A.eval 1 - A.eval (-1) := by
    have hd : ∀ ψ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t ↦ -A.eval (Real.cos t)) (P.eval (Real.cos ψ) * Real.sin ψ) ψ :=
      fun ψ _ ↦ by
        have h := ((hA (Real.cos ψ)).comp ψ (Real.hasDerivAt_cos ψ)).neg
        rwa [mul_neg, neg_neg] at h
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hPcont.comp Real.continuous_cos).mul Real.continuous_sin).intervalIntegrable 0
        Real.pi)).trans (by simp [Real.cos_pi, Real.cos_zero]; ring)
  calc ∑ i : Fin (M + 1),
        gaussLegendreCosPsiWeight M i * P.eval (Real.cos (gaussLegendreCosPsiNode M i))
      = 2 * ∑ i : Fin (M + 1), (Quadrature.gaussLegendreUnitRule M).weights i *
          P.eval (2 * (Quadrature.gaussLegendreUnitRule M).nodes i - 1) := by
          simp only [gaussLegendreCosPsiWeight_def, cos_gaussLegendreCosPsiNode, Finset.mul_sum,
            mul_assoc]
    _ = 2 * ∫ u in (0 : ℝ)..1, P.eval (2 * u - 1) := congrArg (2 * ·) hexact
    _ = ∫ u in (0 : ℝ)..1, 2 * P.eval (2 * u - 1) :=
          (intervalIntegral.integral_const_mul (2 : ℝ) (fun u ↦ P.eval (2 * u - 1))).symm
    _ = A.eval 1 - A.eval (-1) := hI01
    _ = ∫ ψ in (0 : ℝ)..Real.pi, P.eval (Real.cos ψ) * Real.sin ψ := hIpi.symm

/-! ### Algorithm 4: Advanced-time evaluation matrices $\mathbf{W}, \mathbf{V},
$\overline{\mathbf{W}}^{(0,C,S)}, \overline{\mathbf{V}}^{(0,C,S)}$ -/

/-- Entry $(j, i)$ of $\mathbf{W}$ (Algorithm 4): $c_0 \dot{w}_k/(R_i c) + c_0 w_k/R_i^2$. -/
@[expose] def alg4W {nPsi nW : ℕ} (K : ℕ) (dt c a ρ : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i)
    c₀ * lagrangeDeriv1Weights K dt x k / (R * c) + c₀ * lagrangeInterpWeights K x k / R ^ 2
  else 0 else 0
theorem alg4W_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : alg4W (nW := nW) K dt c a ρ ψ nShift = Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i)
    c₀ * lagrangeDeriv1Weights K dt x k / (R * c) + c₀ * lagrangeInterpWeights K x k / R ^ 2
  else 0 else 0 := rfl

/-- Entry $(j, i)$ of $\mathbf{V}$ (Algorithm 4): $-w_k / R_i$. -/
@[expose] def alg4V {nPsi nW : ℕ} (K : ℕ) (dt c a ρ : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then let R := rotatedDist a ρ (ψ i)
    (-(lagrangeInterpWeights K (1 - delayFrac dt c R) ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩ / R))
  else 0 else 0
theorem alg4V_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : alg4V (nW := nW) K dt c a ρ ψ nShift = Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then let R := rotatedDist a ρ (ψ i)
    (-(lagrangeInterpWeights K (1 - delayFrac dt c R) ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩ / R))
  else 0 else 0 := rfl

/-- Printed $\overline{W}^{(0)}_{j,i}$ in Algorithm 4 (line 1071, using $\dot{w}_k/R_i^3$). -/
@[expose] def paperAlg4WBar0 {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₃ := geomFactorF3 a ρ nz (ψ i)
    c₀ * c₃ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeDeriv1Weights K dt x k / R ^ 3
  else 0 else 0
theorem paperAlg4WBar0_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : paperAlg4WBar0 (nW := nW) K dt c a ρ nz ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₃ := geomFactorF3 a ρ nz (ψ i)
    c₀ * c₃ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeDeriv1Weights K dt x k / R ^ 3
  else 0 else 0 := rfl
/-- Printed $\overline{W}^{(C)}_{j,i}$ in Algorithm 4 (line 1076, using $\dot{w}_k/R_i^3$). -/
@[expose] def paperAlg4WBarC {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₁ := geomFactorF1 a ρ nx (ψ i)
    c₀ * c₁ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeDeriv1Weights K dt x k / R ^ 3
  else 0 else 0
theorem paperAlg4WBarC_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : paperAlg4WBarC (nW := nW) K dt c a ρ nx ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₁ := geomFactorF1 a ρ nx (ψ i)
    c₀ * c₁ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeDeriv1Weights K dt x k / R ^ 3
  else 0 else 0 := rfl
/-- Printed $\overline{W}^{(S)}_{j,i}$ in Algorithm 4 (line 1081, using $\dot{w}_k/R_i^3$). -/
@[expose] def paperAlg4WBarS {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₂ := geomFactorF2 a ρ ny (ψ i)
    c₀ * c₂ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeDeriv1Weights K dt x k / R ^ 3
  else 0 else 0
theorem paperAlg4WBarS_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : paperAlg4WBarS (nW := nW) K dt c a ρ ny ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₂ := geomFactorF2 a ρ ny (ψ i)
    c₀ * c₂ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeDeriv1Weights K dt x k / R ^ 3
  else 0 else 0 := rfl

/-- Repaired $\overline{W}^{(0)}_{j,i}$ matching Eq. (15) ($w_k/R_i^3$,
`Manuscript.tex:501-563`). -/
@[expose] def repairedAlg4WBar0 {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₃ := geomFactorF3 a ρ nz (ψ i)
    c₀ * c₃ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeInterpWeights K x k / R ^ 3
  else 0 else 0
theorem repairedAlg4WBar0_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : repairedAlg4WBar0 (nW := nW) K dt c a ρ nz ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₃ := geomFactorF3 a ρ nz (ψ i)
    c₀ * c₃ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nz * Real.cos (ψ i) + 3 * c₀ * c₃) * lagrangeInterpWeights K x k / R ^ 3
  else 0 else 0 := rfl
/-- Repaired $\overline{W}^{(C)}_{j,i}$ matching Eq. (15) ($w_k/R_i^3$,
`Manuscript.tex:501-563`). -/
@[expose] def repairedAlg4WBarC {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₁ := geomFactorF1 a ρ nx (ψ i)
    c₀ * c₁ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeInterpWeights K x k / R ^ 3
  else 0 else 0
theorem repairedAlg4WBarC_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : repairedAlg4WBarC (nW := nW) K dt c a ρ nx ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₁ := geomFactorF1 a ρ nx (ψ i)
    c₀ * c₁ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (nx * Real.sin (ψ i) + 3 * c₀ * c₁) * lagrangeInterpWeights K x k / R ^ 3
  else 0 else 0 := rfl
/-- Repaired $\overline{W}^{(S)}_{j,i}$ matching Eq. (15) ($w_k/R_i^3$,
`Manuscript.tex:501-563`). -/
@[expose] def repairedAlg4WBarS {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₂ := geomFactorF2 a ρ ny (ψ i)
    c₀ * c₂ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeInterpWeights K x k / R ^ 3
  else 0 else 0
theorem repairedAlg4WBarS_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : repairedAlg4WBarS (nW := nW) K dt c a ρ ny ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₀ := geomFactorF0 a ρ (ψ i); let c₂ := geomFactorF2 a ρ ny (ψ i)
    c₀ * c₂ * lagrangeDeriv2Weights K dt x k / (R * c ^ 2) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeDeriv1Weights K dt x k / (R ^ 2 * c) +
      (ny * Real.sin (ψ i) + 3 * c₀ * c₂) * lagrangeInterpWeights K x k / R ^ 3
  else 0 else 0 := rfl

/-- Printed $\overline{V}^{(0)}_{j,i}$ in Algorithm 4 (line 1083, using $1/R_i^3$). -/
@[expose] def paperAlg4VBar0 {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₃ := geomFactorF3 a ρ nz (ψ i)
    (-(c₃ * lagrangeDeriv1Weights K dt x k / (R * c) + c₃ * lagrangeInterpWeights K x k / R ^ 3))
  else 0 else 0
theorem paperAlg4VBar0_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : paperAlg4VBar0 (nW := nW) K dt c a ρ nz ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₃ := geomFactorF3 a ρ nz (ψ i)
    (-(c₃ * lagrangeDeriv1Weights K dt x k / (R * c) + c₃ * lagrangeInterpWeights K x k / R ^ 3))
  else 0 else 0 := rfl
/-- Printed $\overline{V}^{(C)}_{j,i}$ in Algorithm 4 (line 1084, using $1/R_i^3$). -/
@[expose] def paperAlg4VBarC {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₁ := geomFactorF1 a ρ nx (ψ i)
    (-(c₁ * lagrangeDeriv1Weights K dt x k / (R * c) + c₁ * lagrangeInterpWeights K x k / R ^ 3))
  else 0 else 0
theorem paperAlg4VBarC_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : paperAlg4VBarC (nW := nW) K dt c a ρ nx ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₁ := geomFactorF1 a ρ nx (ψ i)
    (-(c₁ * lagrangeDeriv1Weights K dt x k / (R * c) + c₁ * lagrangeInterpWeights K x k / R ^ 3))
  else 0 else 0 := rfl
/-- Printed $\overline{V}^{(S)}_{j,i}$ in Algorithm 4 (line 1085, using $1/R_i^3$). -/
@[expose] def paperAlg4VBarS {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₂ := geomFactorF2 a ρ ny (ψ i)
    (-(c₂ * lagrangeDeriv1Weights K dt x k / (R * c) + c₂ * lagrangeInterpWeights K x k / R ^ 3))
  else 0 else 0
theorem paperAlg4VBarS_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : paperAlg4VBarS (nW := nW) K dt c a ρ ny ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₂ := geomFactorF2 a ρ ny (ψ i)
    (-(c₂ * lagrangeDeriv1Weights K dt x k / (R * c) + c₂ * lagrangeInterpWeights K x k / R ^ 3))
  else 0 else 0 := rfl

/-- Repaired $\overline{V}^{(0)}_{j,i}$ matching Eq. (15) ($1/R_i^2$,
`Manuscript.tex:501-563`). -/
@[expose] def repairedAlg4VBar0 {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₃ := geomFactorF3 a ρ nz (ψ i)
    (-(c₃ * lagrangeDeriv1Weights K dt x k / (R * c) + c₃ * lagrangeInterpWeights K x k / R ^ 2))
  else 0 else 0
theorem repairedAlg4VBar0_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : repairedAlg4VBar0 (nW := nW) K dt c a ρ nz ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₃ := geomFactorF3 a ρ nz (ψ i)
    (-(c₃ * lagrangeDeriv1Weights K dt x k / (R * c) + c₃ * lagrangeInterpWeights K x k / R ^ 2))
  else 0 else 0 := rfl
/-- Repaired $\overline{V}^{(C)}_{j,i}$ matching Eq. (15) ($1/R_i^2$,
`Manuscript.tex:501-563`). -/
@[expose] def repairedAlg4VBarC {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₁ := geomFactorF1 a ρ nx (ψ i)
    (-(c₁ * lagrangeDeriv1Weights K dt x k / (R * c) + c₁ * lagrangeInterpWeights K x k / R ^ 2))
  else 0 else 0
theorem repairedAlg4VBarC_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : repairedAlg4VBarC (nW := nW) K dt c a ρ nx ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₁ := geomFactorF1 a ρ nx (ψ i)
    (-(c₁ * lagrangeDeriv1Weights K dt x k / (R * c) + c₁ * lagrangeInterpWeights K x k / R ^ 2))
  else 0 else 0 := rfl
/-- Repaired $\overline{V}^{(S)}_{j,i}$ matching Eq. (15) ($1/R_i^2$,
`Manuscript.tex:501-563`). -/
@[expose] def repairedAlg4VBarS {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ := Matrix.of fun j i ↦
  if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₂ := geomFactorF2 a ρ ny (ψ i)
    (-(c₂ * lagrangeDeriv1Weights K dt x k / (R * c) + c₂ * lagrangeInterpWeights K x k / R ^ 2))
  else 0 else 0
theorem repairedAlg4VBarS_def {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : repairedAlg4VBarS (nW := nW) K dt c a ρ ny ψ nShift =
  Matrix.of fun j i ↦ if nShift i ≤ j.1 then if h2 : j.1 - nShift i ≤ K then
    let k : Fin (K + 1) := ⟨j.1 - nShift i, Nat.lt_succ_of_le h2⟩
    let R := rotatedDist a ρ (ψ i); let x := 1 - delayFrac dt c R
    let c₂ := geomFactorF2 a ρ ny (ψ i)
    (-(c₂ * lagrangeDeriv1Weights K dt x k / (R * c) + c₂ * lagrangeInterpWeights K x k / R ^ 2))
  else 0 else 0 := rfl

/-- Canonical repaired entry $(j, i)$ of $\overline{W}^{(0)}_{j,i}$ (`repairedAlg4WBar0`). -/
abbrev alg4WBar0 {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ :=
  repairedAlg4WBar0 K dt c a ρ nz ψ nShift
/-- Canonical repaired entry $(j, i)$ of $\overline{W}^{(C)}_{j,i}$ (`repairedAlg4WBarC`). -/
abbrev alg4WBarC {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ :=
  repairedAlg4WBarC K dt c a ρ nx ψ nShift
/-- Canonical repaired entry $(j, i)$ of $\overline{W}^{(S)}_{j,i}$ (`repairedAlg4WBarS`). -/
abbrev alg4WBarS {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ :=
  repairedAlg4WBarS K dt c a ρ ny ψ nShift
/-- Canonical repaired entry $(j, i)$ of $\overline{V}^{(0)}_{j,i}$ (`repairedAlg4VBar0`). -/
abbrev alg4VBar0 {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nz : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ :=
  repairedAlg4VBar0 K dt c a ρ nz ψ nShift
/-- Canonical repaired entry $(j, i)$ of $\overline{V}^{(C)}_{j,i}$ (`repairedAlg4VBarC`). -/
abbrev alg4VBarC {nPsi nW : ℕ} (K : ℕ) (dt c a ρ nx : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ :=
  repairedAlg4VBarC K dt c a ρ nx ψ nShift
/-- Canonical repaired entry $(j, i)$ of $\overline{V}^{(S)}_{j,i}$ (`repairedAlg4VBarS`). -/
abbrev alg4VBarS {nPsi nW : ℕ} (K : ℕ) (dt c a ρ ny : ℝ) (ψ : Fin nPsi → ℝ)
    (nShift : Fin nPsi → ℕ) : Matrix (Fin nW) (Fin nPsi) ℝ :=
  repairedAlg4VBarS K dt c a ρ ny ψ nShift

/-- Counterexample to Algorithm 4 (`Manuscript.tex:1071, 1076, 1081`): static
unit source $1/R^3$ sum with $\dot{w}_k$ vanishes while repaired $w_k$ gives $(n_z\cos\psi +
3 c_0 c_3)/R^3 \ne 0$. -/
theorem errata_alg4_static_source_counterexample (K : ℕ) (dt x R nz ψ c₀ c₃ : ℝ)
    (hR : R ≠ 0) (hgeom : nz * Real.cos ψ + 3 * c₀ * c₃ ≠ 0) :
    (∑ k : Fin (K + 1),
      (nz * Real.cos ψ + 3 * c₀ * c₃) * lagrangeDeriv1Weights K dt x k / R ^ 3) = 0 ∧
    (∑ k : Fin (K + 1),
      (nz * Real.cos ψ + 3 * c₀ * c₃) * lagrangeInterpWeights K x k / R ^ 3) =
      (nz * Real.cos ψ + 3 * c₀ * c₃) / R ^ 3 ∧
    (nz * Real.cos ψ + 3 * c₀ * c₃) / R ^ 3 ≠ 0 := by
  refine ⟨?_, ?_, div_ne_zero hgeom (pow_ne_zero 3 hR)⟩
  · simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_lagrangeDeriv1Weights_eq_zero, mul_zero, zero_mul]
  · simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_lagrangeInterpWeights_eq_one, one_mul]

private theorem lagrange_basis_two_rev_zero_eval :
    (Lagrange.basis Finset.univ (equidistantNodes 2) (2 : Fin 3)).eval 1 = 0 := by
  simpa [equidistantNodes_apply] using
    Lagrange.eval_basis_of_ne (v := equidistantNodes 2) (by decide : (2 : Fin 3) ≠ 1)
      (Finset.mem_univ (1 : Fin 3))
private theorem lagrange_basis_two_rev_zero_deriv_eval :
    (Lagrange.basis Finset.univ (equidistantNodes 2) (2 : Fin 3)).derivative.eval 1 = 1 / 2 := by
  have herase : (Finset.univ : Finset (Fin 3)).erase (Fin.last 2) = {0, 1} := by decide
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Lagrange.basis, herase]
  simp only [Lagrange.basisDivisor, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, equidistantNodes_apply, Fin.isValue, Fin.val_last,
    Nat.cast_ofNat, Fin.val_zero, CharP.cast_eq_zero, sub_zero, Fin.val_one, Nat.cast_one, mul_one,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X]
  norm_num
private theorem lagrange_basis_two_rev_zero_deriv2_eval :
    (Lagrange.basis Finset.univ (equidistantNodes 2) (2 : Fin 3)).derivative.derivative.eval 1 =
      1 := by
  have herase : (Finset.univ : Finset (Fin 3)).erase (Fin.last 2) = {0, 1} := by decide
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Lagrange.basis, herase]
  simp only [Lagrange.basisDivisor, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, equidistantNodes_apply, Fin.isValue, Fin.val_last,
    Nat.cast_ofNat, Fin.val_zero, CharP.cast_eq_zero, sub_zero, Fin.val_one, Nat.cast_one, mul_one,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
  norm_num

/-- Matrix-level counterexample for Algorithm 4 (`Manuscript.tex:1071`): at $a = 1$,
$\rho = 2$, $n_z = 1$, $\psi_0 = 0$, $K = 2, \Delta t = c = 1$, row `0` gives `-3` vs. `-2`. -/
theorem errata_alg4_matrix_static_counterexample :
    (paperAlg4WBar0 (nPsi := 1) (nW := 1) 2 1 1 1 2 1 (fun _ ↦ 0) (fun _ ↦ 0)).mulVec
        (fun _ ↦ 1) 0 = -3 ∧
    (repairedAlg4WBar0 (nPsi := 1) (nW := 1) 2 1 1 1 2 1 (fun _ ↦ 0) (fun _ ↦ 0)).mulVec
        (fun _ ↦ 1) 0 = -2 ∧
    (paperAlg4WBar0 (nPsi := 1) (nW := 1) 2 1 1 1 2 1 (fun _ ↦ 0) (fun _ ↦ 0)).mulVec
        (fun _ ↦ 1) ≠
      (repairedAlg4WBar0 (nPsi := 1) (nW := 1) 2 1 1 1 2 1 (fun _ ↦ 0) (fun _ ↦ 0)).mulVec
        (fun _ ↦ 1) := by
  have hR : rotatedDist 1 2 0 = 1 := by rw [rotatedDist_def, Real.cos_zero]; norm_num
  have hfrac : delayFrac 1 1 1 = 0 := by rw [delayFrac_def, delayStep_def]; norm_num
  have hc0 : geomFactorF0 1 2 0 = 1 := by rw [geomFactorF0_def, hR, Real.cos_zero]; norm_num
  have hc3 : geomFactorF3 1 2 1 0 = -1 := by rw [geomFactorF3_def, hR, Real.cos_zero]; norm_num
  have hrev : ∀ h, (⟨0, h⟩ : Fin 3).rev = 2 := fun _ ↦ rfl
  have hpaper : (paperAlg4WBar0 (nPsi := 1) (nW := 1) 2 1 1 1 2 1 (fun _ ↦ 0)
      (fun _ ↦ 0)).mulVec (fun _ ↦ 1) 0 = -3 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, paperAlg4WBar0_def, Matrix.of_apply,
      Fin.val_zero, ↓reduceDIte, Nat.sub_self, Nat.zero_le, ↓reduceIte, hR, hfrac, sub_zero, hc0,
      hc3, lagrangeDeriv2Weights_apply, lagrangeDeriv1Weights_apply, Function.iterate_succ_apply',
      Function.iterate_zero_apply, hrev, lagrange_basis_two_rev_zero_deriv_eval,
      lagrange_basis_two_rev_zero_deriv2_eval, Real.cos_zero]
    norm_num
  have hrep : (repairedAlg4WBar0 (nPsi := 1) (nW := 1) 2 1 1 1 2 1 (fun _ ↦ 0)
      (fun _ ↦ 0)).mulVec (fun _ ↦ 1) 0 = -2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, repairedAlg4WBar0_def,
      Matrix.of_apply, Fin.val_zero, ↓reduceDIte, Nat.sub_self, Nat.zero_le, ↓reduceIte, hR, hfrac,
      sub_zero, hc0, hc3, lagrangeInterpWeights_apply, lagrangeDeriv1Weights_apply,
      lagrangeDeriv2Weights_apply, Function.iterate_succ_apply', Function.iterate_zero_apply, hrev,
      lagrange_basis_two_rev_zero_eval, lagrange_basis_two_rev_zero_deriv_eval,
      lagrange_basis_two_rev_zero_deriv2_eval, Real.cos_zero]
    norm_num
  refine ⟨hpaper, hrep, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0; rw [hpaper, hrep] at h0; norm_num at h0

/-- Counterexample to Algorithm 4 (`Manuscript.tex:1083-1085`): printed
$\overline{V}^{(0,C,S)}_{ji}$ divides $w_k$ by $R_i^3$ instead of $R_i^2$, yielding $-c_3/R^3$
vs. $-c_3/R^2$ (at $a = 1, \rho = 2, \psi = \pi, n_z = 1$, $1/27 \ne 1/9$). -/
theorem errata_alg4_vbar_power_counterexample (K : ℕ) (x R c₃ : ℝ)
    (hR0 : R ≠ 0) (hR1 : R ≠ 1) (hc3 : c₃ ≠ 0) :
    (∑ k : Fin (K + 1), -(c₃ * lagrangeInterpWeights K x k / R ^ 3)) = -c₃ / R ^ 3 ∧
    (∑ k : Fin (K + 1), -(c₃ * lagrangeInterpWeights K x k / R ^ 2)) = -c₃ / R ^ 2 ∧
    -c₃ / R ^ 3 ≠ -c₃ / R ^ 2 ∧ rotatedDist 1 2 Real.pi = 3 ∧
    geomFactorF3 1 2 1 Real.pi = -1 ∧
    (∑ k : Fin (K + 1), -(geomFactorF3 1 2 1 Real.pi * lagrangeInterpWeights K x k /
      rotatedDist 1 2 Real.pi ^ 3)) = 1 / 27 ∧
    (∑ k : Fin (K + 1), -(geomFactorF3 1 2 1 Real.pi * lagrangeInterpWeights K x k /
      rotatedDist 1 2 Real.pi ^ 2)) = 1 / 9 := by
  have hsum : ∀ (m : ℕ) (c r : ℝ),
      (∑ k : Fin (K + 1), -(c * lagrangeInterpWeights K x k / r ^ m)) = -c / r ^ m := fun m c r ↦ by
    simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      sum_lagrangeInterpWeights_eq_one, mul_one, neg_div]
  have hneq : -c₃ / R ^ 3 ≠ -c₃ / R ^ 2 := by
    intro heq; have h1 := congrArg (· * R ^ 3) heq; field_simp [hR0] at h1; exact hR1 (by linarith)
  have hRpi : rotatedDist 1 2 Real.pi = 3 := by
    rw [rotatedDist_def, Real.cos_pi,
      show (2 : ℝ) ^ 2 + 1 ^ 2 - 2 * 2 * 1 * (-1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc3pi : geomFactorF3 1 2 1 Real.pi = -1 := by
    rw [geomFactorF3_def, hRpi, Real.cos_pi]; norm_num
  exact ⟨hsum 3 c₃ R, hsum 2 c₃ R, hneq, hRpi, hc3pi, by rw [hsum, hRpi, hc3pi]; norm_num,
    by rw [hsum, hRpi, hc3pi]; norm_num⟩

end Papers.arxiv_2506_04809
