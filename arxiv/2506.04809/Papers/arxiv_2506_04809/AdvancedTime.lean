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

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Taylor

/-!
# Advanced-Time Delay Decomposition, Lagrange Weights, and Error Scaling

Formalizes the temporal delay decomposition and reversed equidistant Lagrange interpolation and
differentiation weights of Section 2.1 and Algorithm 4 of
`Manuscript.tex`:
- Transit-time delay decomposition $R/c = (n + \delta)\Delta t$ with $0 \le \delta < 1$.
- Reversed $(K + 1)$-point equidistant Lagrange interpolation and first/second derivative weights
  $w_k, \dot{w}_k, \ddot{w}_k$, polynomial reproduction identities, and constant-sum properties.
- Temporal error-order scaling bounds of orders $(\Delta t)^{K+1}$, $(\Delta t)^K$, and
  $(\Delta t)^{K-1}$.

Matrix assembly and scatter-increment equivalence
(Eqs. (3)–(6), `Manuscript.tex:268–332`) live in
`Papers.arxiv_2506_04809.AdvancedTimeMatrix`.

## Main declarations

* `Papers.arxiv_2506_04809.delayStep`, `delayFrac`, `delay_decomp_eq`: integer delay step
  $n = \lfloor R/(c\Delta t)\rfloor$ and fractional delay $\delta \in [0, 1)$.
* `Papers.arxiv_2506_04809.equidistantNodes`, `lagrangeInterpWeights`,
  `lagrangeDeriv1Weights`, `lagrangeDeriv2Weights`: reversed $(K+1)$-point equidistant Lagrange
  interpolation and first/second derivative weights.
* `Papers.arxiv_2506_04809.lagrangeInterpWeights_poly_exact`,
  `lagrangeDeriv1Weights_poly_exact`, `lagrangeDeriv2Weights_poly_exact`: exact reproduction of
  values and first/second derivatives for polynomials of degree $\le K$.
* `Papers.arxiv_2506_04809.lagrangeInterpWeights_error_le`,
  `lagrangeDeriv1Weights_error_le`, `lagrangeDeriv2Weights_error_le`: explicit error-order
  scaling bounds of orders $(\Delta t)^{K+1}$, $(\Delta t)^K$, and $(\Delta t)^{K-1}$.

## Source correspondence

* `Manuscript.tex` (Section 2.1, `Manuscript.tex:245–343` and Algorithm 4,
  `Manuscript.tex:1040–1092`):
  - Temporal interpolation and differentiation error scaling (Section 2.1, lines 315–322):
    `lagrangeInterpWeights_error_le`, `lagrangeDeriv1Weights_error_le`,
    `lagrangeDeriv2Weights_error_le`.
  - Algorithm 4 (`Manuscript.tex:1051–1058`): `delayStep`, `delayFrac`,
    `lagrangeInterpWeights`, `lagrangeDeriv1Weights`, `lagrangeDeriv2Weights`.

## Formalization notes

None for temporal delay decomposition and Lagrange weights; see `README.md`
(`## Formalization Notes`) for Section 2.1 conventions and discrepancies in Section 2.2 and
Appendix A.
-/

public section

noncomputable section

open Finset Polynomial

namespace Papers.arxiv_2506_04809

/-! ### Transit-time delay decomposition $R/c = (n + \delta)\Delta t$ -/

/-- Integer transit-time step $n = \lfloor R / (c \Delta t) \rfloor$. -/
@[expose] def delayStep (dt c R : ℝ) : ℤ := ⌊R / (c * dt)⌋

theorem delayStep_def (dt c R : ℝ) : delayStep dt c R = ⌊R / (c * dt)⌋ := rfl

/-- Fractional transit-time offset
$\delta = R / (c \Delta t) - \lfloor R / (c \Delta t) \rfloor$. -/
@[expose] def delayFrac (dt c R : ℝ) : ℝ := R / (c * dt) - (delayStep dt c R : ℝ)

theorem delayFrac_def (dt c R : ℝ) :
    delayFrac dt c R = R / (c * dt) - (delayStep dt c R : ℝ) := rfl

/-- The fractional transit-time offset satisfies $0 \le \delta$. -/
theorem delayFrac_nonneg (dt c R : ℝ) : 0 ≤ delayFrac dt c R :=
  Int.fract_nonneg (R / (c * dt))

/-- The fractional transit-time offset satisfies $\delta < 1$. -/
theorem delayFrac_lt_one (dt c R : ℝ) : delayFrac dt c R < 1 :=
  Int.fract_lt_one (R / (c * dt))

/-- Exact decomposition $R/c = (n + \delta)\Delta t$ for $c \Delta t \ne 0$. -/
theorem delay_decomp_eq {dt c : ℝ} (hcdt : c * dt ≠ 0) (R : ℝ) :
    R / c = ((delayStep dt c R : ℝ) + delayFrac dt c R) * dt := by
  have hdt : dt ≠ 0 := right_ne_zero_of_mul hcdt
  have hc : c ≠ 0 := left_ne_zero_of_mul hcdt
  rw [delayFrac_def, delayStep_def]
  field_simp [hdt, hc]
  ring

/-! ### Reversed equidistant Lagrange interpolation and differentiation weights -/

/-- Equidistant integer nodes $0, 1, \dots, K$ in $\mathbb{R}$. -/
@[expose] def equidistantNodes (K : ℕ) : Fin (K + 1) → ℝ := fun k ↦ (k : ℝ)

theorem equidistantNodes_def (K : ℕ) : equidistantNodes K = fun k : Fin (K + 1) ↦ (k : ℝ) := rfl

@[simp, grind =]
theorem equidistantNodes_apply (K : ℕ) (k : Fin (K + 1)) : equidistantNodes K k = (k : ℝ) := rfl

/-- The equidistant integer nodes `equidistantNodes K` are strictly increasing, hence injective. -/
theorem injective_equidistantNodes (K : ℕ) : Function.Injective (equidistantNodes K) := by
  intro i j hij
  ext
  exact Nat.cast_injective hij

/-- Reversed Lagrange interpolation weights $w_k = \ell_{K - k}(x)$ for $k = 0, \dots, K$ on
equidistant nodes $\{0, 1, \dots, K\}$. -/
@[expose] def lagrangeInterpWeights (K : ℕ) (x : ℝ) : Fin (K + 1) → ℝ :=
  fun k ↦ (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).eval x

theorem lagrangeInterpWeights_def (K : ℕ) (x : ℝ) :
    lagrangeInterpWeights K x =
      fun k ↦ (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).eval x := rfl

@[simp, grind =]
theorem lagrangeInterpWeights_apply (K : ℕ) (x : ℝ) (k : Fin (K + 1)) :
    lagrangeInterpWeights K x k =
      (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).eval x := rfl

/-- First-derivative Lagrange weights $\dot{w}_k = \ell'_{K - k}(x) / \Delta t$. -/
@[expose] def lagrangeDeriv1Weights (K : ℕ) (dt x : ℝ) : Fin (K + 1) → ℝ :=
  fun k ↦ dt⁻¹ * (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).derivative.eval x

theorem lagrangeDeriv1Weights_def (K : ℕ) (dt x : ℝ) :
    lagrangeDeriv1Weights K dt x =
      fun k ↦ dt⁻¹ *
        (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).derivative.eval x := rfl

@[simp, grind =]
theorem lagrangeDeriv1Weights_apply (K : ℕ) (dt x : ℝ) (k : Fin (K + 1)) :
    lagrangeDeriv1Weights K dt x k =
      dt⁻¹ * (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).derivative.eval x := rfl

/-- Second-derivative Lagrange weights $\ddot{w}_k = \ell''_{K - k}(x) / (\Delta t)^2$. -/
@[expose] def lagrangeDeriv2Weights (K : ℕ) (dt x : ℝ) : Fin (K + 1) → ℝ :=
  fun k ↦ (dt ^ 2)⁻¹ *
    (Polynomial.derivative^[2]
      (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k))).eval x

theorem lagrangeDeriv2Weights_def (K : ℕ) (dt x : ℝ) :
    lagrangeDeriv2Weights K dt x =
      fun k ↦ (dt ^ 2)⁻¹ *
        (Polynomial.derivative^[2]
          (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k))).eval x := rfl

@[simp, grind =]
theorem lagrangeDeriv2Weights_apply (K : ℕ) (dt x : ℝ) (k : Fin (K + 1)) :
    lagrangeDeriv2Weights K dt x k =
      (dt ^ 2)⁻¹ *
        (Polynomial.derivative^[2]
          (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k))).eval x := rfl

private theorem sum_rev_lagrange_basis_eq_nodalReconstruct (K : ℕ) (v : Fin (K + 1) → ℝ) (x : ℝ) :
    ∑ k : Fin (K + 1),
        (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).eval x * v (Fin.rev k) =
      Lagrange.nodalReconstruct (equidistantNodes K) v x := by
  rw [Lagrange.nodalReconstruct_apply]
  refine (Equiv.sum_comp Fin.revPerm fun k ↦
    (Lagrange.basis Finset.univ (equidistantNodes K) k).eval x * v k).trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [smul_eq_mul, mul_comm]

/-- Polynomial reproduction for `lagrangeInterpWeights`: for any polynomial `P` of degree
at most `K`, pairing `lagrangeInterpWeights K x` with reversed nodal evaluations reproduces
`P.eval x` exactly. -/
theorem lagrangeInterpWeights_poly_exact {K : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ K) (x : ℝ) :
    ∑ k : Fin (K + 1), lagrangeInterpWeights K x k * P.eval ((Fin.rev k : ℕ) : ℝ) =
      P.eval x := by
  have h1 : (∑ k : Fin (K + 1),
      (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).eval x *
        P.eval (equidistantNodes K (Fin.rev k))) =
      Lagrange.nodalReconstruct (equidistantNodes K) (fun j ↦ P.eval (equidistantNodes K j)) x :=
    sum_rev_lagrange_basis_eq_nodalReconstruct K (fun j ↦ P.eval (equidistantNodes K j)) x
  simpa [lagrangeInterpWeights_apply, equidistantNodes_apply] using
    h1.trans (Lagrange.nodalReconstruct_eval_poly (injective_equidistantNodes K) hP x)

/-- Partition of unity: the Lagrange interpolation weights sum to `1`. -/
theorem sum_lagrangeInterpWeights_eq_one (K : ℕ) (x : ℝ) :
    ∑ k : Fin (K + 1), lagrangeInterpWeights K x k = 1 := by
  have h := lagrangeInterpWeights_poly_exact (K := K) (P := 1) (by simp) x
  simpa using h

private theorem rev_poly_ident {K : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ K) :
    ∑ k : Fin (K + 1),
        P.eval ((Fin.rev k : ℕ) : ℝ) •
          Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k) = P := by
  have hdeg : P.degree < (Finset.univ : Finset (Fin (K + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  have hinterp := (Lagrange.eq_interpolate (injective_equidistantNodes K).injOn hdeg).symm
  rw [Lagrange.interpolate_apply] at hinterp
  have hrev := Equiv.sum_comp Fin.revPerm fun k : Fin (K + 1) ↦
    P.eval ((k : ℕ) : ℝ) • Lagrange.basis Finset.univ (equidistantNodes K) k
  dsimp only [Fin.revPerm, Function.Involutive.coe_toPerm] at hrev
  rw [hrev]
  convert hinterp using 2 with k
  simp [Algebra.smul_def, equidistantNodes_apply]

/-- Exact first-derivative reproduction for `lagrangeDeriv1Weights` on polynomials of degree
at most `K`. -/
theorem lagrangeDeriv1Weights_poly_exact {K : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ K) (dt x : ℝ) :
    ∑ k : Fin (K + 1), lagrangeDeriv1Weights K dt x k * P.eval ((Fin.rev k : ℕ) : ℝ) =
      dt⁻¹ * P.derivative.eval x := by
  have hpoly := congrArg Polynomial.derivative (rev_poly_ident hP)
  rw [map_sum] at hpoly
  have heval := congrArg (Polynomial.eval x) hpoly
  rw [Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul] at heval
  simp only [lagrangeDeriv1Weights_apply, mul_assoc, ← Finset.mul_sum]
  rw [← heval]
  refine congrArg (dt⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

/-- The first-derivative Lagrange weights sum to `0` (exact differentiation of constants). -/
theorem sum_lagrangeDeriv1Weights_eq_zero (K : ℕ) (dt x : ℝ) :
    ∑ k : Fin (K + 1), lagrangeDeriv1Weights K dt x k = 0 := by
  have h := lagrangeDeriv1Weights_poly_exact (K := K) (P := 1) (by simp) dt x
  simpa using h

/-- Exact second-derivative reproduction for `lagrangeDeriv2Weights` on polynomials of degree
at most `K`. -/
theorem lagrangeDeriv2Weights_poly_exact {K : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ K) (dt x : ℝ) :
    ∑ k : Fin (K + 1), lagrangeDeriv2Weights K dt x k * P.eval ((Fin.rev k : ℕ) : ℝ) =
      (dt ^ 2)⁻¹ * (Polynomial.derivative^[2] P).eval x := by
  have h1 := congrArg Polynomial.derivative (rev_poly_ident hP)
  have h2 := congrArg Polynomial.derivative h1
  rw [map_sum, map_sum] at h2
  have heval := congrArg (Polynomial.eval x) h2
  rw [Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul] at heval
  simp only [lagrangeDeriv2Weights_apply, mul_assoc, ← Finset.mul_sum]
  rw [Function.iterate_succ_apply', Function.iterate_one, ← heval]
  refine congrArg ((dt ^ 2)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Function.iterate_succ_apply', Function.iterate_one]
  ring

/-- The second-derivative Lagrange weights sum to `0`
(exact second differentiation of constants). -/
theorem sum_lagrangeDeriv2Weights_eq_zero (K : ℕ) (dt x : ℝ) :
    ∑ k : Fin (K + 1), lagrangeDeriv2Weights K dt x k = 0 := by
  have h := lagrangeDeriv2Weights_poly_exact (K := K) (P := 1) (by simp) dt x
  simpa using h

/-! ### Temporal interpolation and differentiation error-order scaling bounds -/

private theorem abs_sub_taylorWithinEval_le {K : ℕ} {a₀ b₀ B : ℝ} (hab : a₀ < b₀)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (K + 1) f (Set.Icc a₀ b₀))
    (hB : ∀ t ∈ Set.Icc a₀ b₀, |iteratedDeriv (K + 1) f t| ≤ B)
    {a s : ℝ} (ha : a ∈ Set.Icc a₀ b₀) (hs : s ∈ Set.Icc a₀ b₀) :
    |f s - taylorWithinEval f K (Set.Icc a₀ b₀) a s| ≤
      B * (b₀ - a₀) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB a₀ (Set.left_mem_Icc.mpr hab.le))
  have hfac_pos : (0 : ℝ) < ((K + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  by_cases hsa : s = a
  · subst hsa; rw [taylorWithinEval_self, sub_self, abs_zero]
    have hba : 0 ≤ b₀ - a₀ := sub_nonneg.mpr hab.le; positivity
  · have hsub : Set.uIcc a s ⊆ Set.Icc a₀ b₀ := Set.uIcc_subset_Icc ha hs
    have htay_eq : taylorWithinEval f K (Set.uIcc a s) a s =
        taylorWithinEval f K (Set.Icc a₀ b₀) a s := by
      rw [taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun j hj ↦ congrArg _ ?_
      have hjK : j ≤ K + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ K)
      have hfd := iteratedFDerivWithin_subset hsub (uniqueDiffOn_uIcc (Ne.symm hsa))
        (uniqueDiffOn_Icc hab) (hf.of_le (by exact_mod_cast hjK)) Set.left_mem_uIcc
      simpa only [iteratedDerivWithin] using congrArg (fun m ↦ m (fun _ ↦ 1)) hfd
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hsa) (hf.mono hsub)
    rw [← htay_eq, hc_eq, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos]
    have hdist : |s - a| ≤ b₀ - a₀ :=
      abs_sub_le_iff.mpr ⟨by linarith [hs.2, ha.1], by linarith [hs.1, ha.2]⟩
    have hderiv : |iteratedDeriv (K + 1) f c| ≤ B := hB c (hsub (Set.uIoo_subset_uIcc_self hc_mem))
    gcongr

private def taylorScaledPoly (K : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (t₀ dt x : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (K + 1),
    Polynomial.C (((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j f I (t₀ + x * dt)) * dt ^ j) *
      (Polynomial.X - Polynomial.C x) ^ j

private theorem natDegree_taylorScaledPoly_le (K : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (t₀ dt x : ℝ) :
    (taylorScaledPoly K f I t₀ dt x).natDegree ≤ K := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le K, fun j hj ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

private theorem eval_taylorScaledPoly (K : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (t₀ dt x u : ℝ) :
    (taylorScaledPoly K f I t₀ dt x).eval u =
      taylorWithinEval f K I (t₀ + x * dt) (t₀ + u * dt) := by
  rw [taylorScaledPoly, Polynomial.eval_finsetSum, taylor_within_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul]
  rw [show t₀ + u * dt - (t₀ + x * dt) = (u - x) * dt by ring, mul_pow]; ring

private theorem eval_deriv_taylorScaledPoly {K : ℕ} (hK : 1 ≤ K) (f : ℝ → ℝ) (I : Set ℝ)
    (t₀ dt x : ℝ) :
    (taylorScaledPoly K f I t₀ dt x).derivative.eval x =
      dt * iteratedDerivWithin 1 f I (t₀ + x * dt) := by
  rw [taylorScaledPoly, map_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ j : ℕ,
      (Polynomial.C (((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j f I (t₀ + x * dt)) * dt ^ j) *
          (Polynomial.X - Polynomial.C x) ^ j).derivative.eval x =
        if j = 1 then dt * iteratedDerivWithin 1 f I (t₀ + x * dt) else 0 := fun j ↦ by
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rcases j with _ | j
    · simp
    · rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one]
      rcases j with _ | j <;> simp [mul_comm]
  simp_rw [hterm]; rw [Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (show 1 < K + 1 by omega)]

private theorem eval_deriv2_taylorScaledPoly {K : ℕ} (hK : 2 ≤ K) (f : ℝ → ℝ) (I : Set ℝ)
    (t₀ dt x : ℝ) :
    (Polynomial.derivative^[2] (taylorScaledPoly K f I t₀ dt x)).eval x =
      dt ^ 2 * iteratedDerivWithin 2 f I (t₀ + x * dt) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, taylorScaledPoly, map_sum, map_sum,
    Polynomial.eval_finsetSum]
  have hterm : ∀ j : ℕ,
      (Polynomial.C (((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j f I (t₀ + x * dt)) * dt ^ j) *
          (Polynomial.X - Polynomial.C x) ^ j).derivative.derivative.eval x =
        if j = 2 then dt ^ 2 * iteratedDerivWithin 2 f I (t₀ + x * dt) else 0 := fun j ↦ by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
    rcases j with _ | _ | j
    · simp
    · simp
    · rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        mul_one]
      rcases j with _ | j
      · simp [Nat.factorial]; ring
      · simp
  simp_rw [hterm]; rw [Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (show 2 < K + 1 by omega)]

private theorem weighted_taylor_error_le {K : ℕ} (hK : 1 ≤ K) {t₀ dt B x : ℝ} (hdt : 0 < dt)
    (hx : x ∈ Set.Icc (0 : ℝ) (K : ℝ)) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (K + 1) f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + (K : ℝ) * dt), |iteratedDeriv (K + 1) f t| ≤ B)
    (w : Fin (K + 1) → ℝ) (v : ℝ)
    (hrepro : v = ∑ k : Fin (K + 1), w k *
      (taylorScaledPoly K f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)) t₀ dt x).eval
        ((Fin.rev k : ℕ) : ℝ)) :
    |v - ∑ k : Fin (K + 1), w k * f (t₀ + (Fin.rev k : ℕ) * dt)| ≤
      (∑ k : Fin (K + 1), |w k|) *
        (B * ((K : ℝ) * dt) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  have hab : t₀ < t₀ + (K : ℝ) * dt := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
  let I : Set ℝ := Set.Icc t₀ (t₀ + (K : ℝ) * dt)
  let Q : ℝ[X] := taylorScaledPoly K f I t₀ dt x
  have ha : t₀ + x * dt ∈ I := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hdiff : v - ∑ k : Fin (K + 1), w k * f (t₀ + (Fin.rev k : ℕ) * dt) =
      ∑ k : Fin (K + 1), w k * (Q.eval ((Fin.rev k : ℕ) : ℝ) - f (t₀ + (Fin.rev k : ℕ) * dt)) := by
    rw [hrepro, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set M : ℝ := B * ((K : ℝ) * dt) ^ (K + 1) / ((K + 1).factorial : ℝ)
  have hnode : ∀ k : Fin (K + 1),
      |Q.eval ((Fin.rev k : ℕ) : ℝ) - f (t₀ + (Fin.rev k : ℕ) * dt)| ≤ M := fun k ↦ by
    have hk_le : ((Fin.rev k : ℕ) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Fin.rev k).2)
    have hk_mem : t₀ + ((Fin.rev k : ℕ) : ℝ) * dt ∈ I :=
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (Fin.rev k : ℕ)], by nlinarith⟩
    rw [abs_sub_comm, eval_taylorScaledPoly]
    simpa [M, add_sub_cancel_left] using abs_sub_taylorWithinEval_le hab hf hB ha hk_mem
  calc |v - ∑ k : Fin (K + 1), w k * f (t₀ + (Fin.rev k : ℕ) * dt)|
      ≤ ∑ k : Fin (K + 1), |w k *
          (Q.eval ((Fin.rev k : ℕ) : ℝ) - f (t₀ + (Fin.rev k : ℕ) * dt))| :=
        hdiff ▸ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (K + 1), |w k| * M := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hnode k) (abs_nonneg _)
    _ = (∑ k : Fin (K + 1), |w k|) * M := (Finset.sum_mul ..).symm

/-- Temporal Lagrange interpolation error-order scaling bound of order $(\Delta t)^{K+1}$ on
equidistant steps `t₀ + k * dt` (`0 ≤ k ≤ K`). -/
theorem lagrangeInterpWeights_error_le {K : ℕ} {t₀ dt B x : ℝ} (hdt : 0 < dt)
    (hx : x ∈ Set.Icc (0 : ℝ) (K : ℝ)) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (K + 1) f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + (K : ℝ) * dt), |iteratedDeriv (K + 1) f t| ≤ B) :
    |f (t₀ + x * dt) -
        ∑ k : Fin (K + 1), lagrangeInterpWeights K x k * f (t₀ + (Fin.rev k : ℕ) * dt)| ≤
      (B * (K : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ)) *
        (1 + Lagrange.lebesgueSum (equidistantNodes K) x) * dt ^ (K + 1) := by
  by_cases hK : K = 0
  · subst hK; have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1; subst hx0; simp
  · have hrepro : f (t₀ + x * dt) = ∑ k : Fin (K + 1), lagrangeInterpWeights K x k *
        (taylorScaledPoly K f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)) t₀ dt x).eval
          ((Fin.rev k : ℕ) : ℝ) := by
      rw [lagrangeInterpWeights_poly_exact (natDegree_taylorScaledPoly_le ..) x,
        eval_taylorScaledPoly, taylorWithinEval_self]
    have hleb : ∑ k : Fin (K + 1), |lagrangeInterpWeights K x k| =
        Lagrange.lebesgueSum (equidistantNodes K) x := by
      rw [Lagrange.lebesgueSum_apply]
      simpa [lagrangeInterpWeights_apply] using Equiv.sum_comp Fin.revPerm
        (fun k : Fin (K + 1) ↦ |(Lagrange.basis Finset.univ (equidistantNodes K) k).eval x|)
    have hB₀ : 0 ≤ B := (abs_nonneg _).trans
      (hB t₀ (Set.left_mem_Icc.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) K])))
    have hM₀ : 0 ≤ B * ((K : ℝ) * dt) ^ (K + 1) / ((K + 1).factorial : ℝ) := by positivity
    calc |f (t₀ + x * dt) -
            ∑ k : Fin (K + 1), lagrangeInterpWeights K x k * f (t₀ + (Fin.rev k : ℕ) * dt)|
        ≤ Lagrange.lebesgueSum (equidistantNodes K) x *
            (B * ((K : ℝ) * dt) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
          rw [← hleb]
          exact weighted_taylor_error_le (Nat.pos_of_ne_zero hK) hdt hx hf hB _ _ hrepro
      _ ≤ (1 + Lagrange.lebesgueSum (equidistantNodes K) x) *
            (B * ((K : ℝ) * dt) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by nlinarith
      _ = (B * (K : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ)) *
            (1 + Lagrange.lebesgueSum (equidistantNodes K) x) * dt ^ (K + 1) := by
          rw [mul_pow]; ring

/-- Temporal first-derivative Lagrange error-order scaling bound of order $(\Delta t)^K$ for
$K \ge 1$ on equidistant steps `t₀ + k * dt` (`0 ≤ k ≤ K`). -/
theorem lagrangeDeriv1Weights_error_le {K : ℕ} (hK : 1 ≤ K) {t₀ dt B x : ℝ} (hdt : 0 < dt)
    (hx : x ∈ Set.Icc (0 : ℝ) (K : ℝ)) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (K + 1) f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)))
    (hf_diff : DifferentiableAt ℝ f (t₀ + x * dt))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + (K : ℝ) * dt), |iteratedDeriv (K + 1) f t| ≤ B) :
    |deriv f (t₀ + x * dt) -
        ∑ k : Fin (K + 1), lagrangeDeriv1Weights K dt x k * f (t₀ + (Fin.rev k : ℕ) * dt)| ≤
      (∑ k : Fin (K + 1),
          |(Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).derivative.eval x|) *
        (B * (K : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ)) * dt ^ K := by
  have hab : t₀ < t₀ + (K : ℝ) * dt := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
  have ha : t₀ + x * dt ∈ Set.Icc t₀ (t₀ + (K : ℝ) * dt) :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hrepro : deriv f (t₀ + x * dt) = ∑ k : Fin (K + 1), lagrangeDeriv1Weights K dt x k *
      (taylorScaledPoly K f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)) t₀ dt x).eval
        ((Fin.rev k : ℕ) : ℝ) := by
    rw [lagrangeDeriv1Weights_poly_exact (natDegree_taylorScaledPoly_le ..) dt x,
      eval_deriv_taylorScaledPoly hK, iteratedDerivWithin_one,
      hf_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab _ ha),
      inv_mul_cancel_left₀ hdt.ne']
  have hweights : ∑ k : Fin (K + 1), |lagrangeDeriv1Weights K dt x k| =
      dt⁻¹ * ∑ k : Fin (K + 1),
        |(Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k)).derivative.eval x| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [lagrangeDeriv1Weights_apply, abs_mul, abs_of_pos (inv_pos.mpr hdt)]
  refine (weighted_taylor_error_le hK hdt hx hf hB _ _ hrepro).trans_eq ?_
  rw [hweights, mul_pow]; field_simp [hdt.ne']; rw [pow_succ]; ring

/-- Temporal second-derivative Lagrange error-order scaling bound of order $(\Delta t)^{K-1}$ for
$K \ge 2$ on equidistant steps `t₀ + k * dt` (`0 ≤ k ≤ K`). -/
theorem lagrangeDeriv2Weights_error_le {K : ℕ} (hK : 2 ≤ K) {t₀ dt B x : ℝ} (hdt : 0 < dt)
    (hx : x ∈ Set.Icc (0 : ℝ) (K : ℝ)) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (K + 1) f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)))
    (hf_at : ContDiffAt ℝ 2 f (t₀ + x * dt))
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + (K : ℝ) * dt), |iteratedDeriv (K + 1) f t| ≤ B) :
    |iteratedDeriv 2 f (t₀ + x * dt) -
        ∑ k : Fin (K + 1), lagrangeDeriv2Weights K dt x k * f (t₀ + (Fin.rev k : ℕ) * dt)| ≤
      (∑ k : Fin (K + 1),
          |(Polynomial.derivative^[2]
            (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k))).eval x|) *
        (B * (K : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ)) * dt ^ (K - 1) := by
  have hab : t₀ < t₀ + (K : ℝ) * dt := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
  have ha : t₀ + x * dt ∈ Set.Icc t₀ (t₀ + (K : ℝ) * dt) :=
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hrepro : iteratedDeriv 2 f (t₀ + x * dt) =
      ∑ k : Fin (K + 1), lagrangeDeriv2Weights K dt x k *
        (taylorScaledPoly K f (Set.Icc t₀ (t₀ + (K : ℝ) * dt)) t₀ dt x).eval
          ((Fin.rev k : ℕ) : ℝ) := by
    rw [lagrangeDeriv2Weights_poly_exact (natDegree_taylorScaledPoly_le ..) dt x,
      eval_deriv2_taylorScaledPoly hK,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf_at ha,
      inv_mul_cancel_left₀ (pow_ne_zero 2 hdt.ne')]
  have hweights : ∑ k : Fin (K + 1), |lagrangeDeriv2Weights K dt x k| =
      (dt ^ 2)⁻¹ * ∑ k : Fin (K + 1),
        |(Polynomial.derivative^[2]
          (Lagrange.basis Finset.univ (equidistantNodes K) (Fin.rev k))).eval x| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [lagrangeDeriv2Weights_apply, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hdt 2))]
  have hpow : dt ^ (K + 1) = dt ^ (K - 1) * dt ^ 2 := by rw [← pow_add]; congr 1; omega
  refine (weighted_taylor_error_le (by omega) hdt hx hf hB _ _ hrepro).trans_eq ?_
  rw [hweights, mul_pow, hpow]; field_simp [hdt.ne']

end Papers.arxiv_2506_04809
