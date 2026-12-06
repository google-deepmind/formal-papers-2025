module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen,
   "Rational Approximation", arXiv:2501.00902, https://arxiv.org/abs/2501.00902.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HermiteRationalIntegral
public import PaperLib.Analysis.Complex.RationalMinimax.BranchPoint

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Walsh Potential, Cauchy–Hermite Contour Integrals, and $\rho^2$ Orthogonality Squaring

This module formalizes Equations (1)–(2) and the Walsh–Gonchar–Stahl contour orthogonality and
$\rho^2$ squaring mechanism from Lloyd N. Trefethen's survey *Rational Approximation*
(`arXiv:2501.00902`, lines 161–199):

1. **Walsh potential function** (`Papers.arxiv_2501_00902.walshPotential`): the rational
   potential $\phi(z) = \prod_{k=0}^n (z - z_k) / \prod_{k=1}^n (z - \pi_k)$ associated with
   interpolation nodes $z_0, \dots, z_n$ and rational poles $\pi_1, \dots, \pi_n$, together with
   its nodal polynomial and Hermite-weight quotient identities.
2. **Cauchy–Hermite contour integral**
   (`Papers.arxiv_2501_00902.walsh_hermite_contourIntegral_eq`,
   `Papers.arxiv_2501_00902.walsh_hermite_contourIntegral_general_eq`): Eq. (2), expressing
   $f(z) - p(z)/q(z)$ as $(2\pi i)^{-1} \int_\gamma (\phi(z)/\phi(t)) f(t)/(t - z)\,dt$, both for
   finite poles and for arbitrary `p, q : ℂ[X]` with `p.natDegree ≤ n` (allowing `q.natDegree < n`
   when some poles lie at infinity).
3. **Absolute-value upper bounds**
   (`Papers.arxiv_2501_00902.norm_sub_rational_le_of_walsh_contourIntegral`,
   `Papers.arxiv_2501_00902.ratBestError_le_of_hermite_contourIntegral`,
   `Papers.arxiv_2501_00902.ratBestError_le_of_walsh_contourIntegral`): pointwise and uniform
   minimax upper bounds obtained by taking absolute values inside Eq. (2).
4. **Contour orthogonality cancellation and $\rho^2$ squaring**
   (`Papers.arxiv_2501_00902.contour_orthogonality_iff_eval_zero`,
   `Papers.arxiv_2501_00902.walsh_squared_contourIntegral_of_orthogonality`,
   `Papers.arxiv_2501_00902.ratBestError_le_sq_of_walsh_orthogonality`): characterization of
   $n$-moment contour orthogonality via residue evaluation and Vandermonde nonsingularity,
   upgrade of Eq. (2) to the squared-potential error representation and $\varepsilon^2$ minimax
   bound, and concrete witnesses (`Papers.arxiv_2501_00902.walsh_two_n_plus_one_squaring_witness`,
   `Papers.arxiv_2501_00902.pade_sqrt_rho_squared_witness`,
   `Papers.arxiv_2501_00902.pade_sqrt_rho_squared_closedBall_witness`).

## Main declarations

* `Papers.arxiv_2501_00902.walshPotential`, `Papers.arxiv_2501_00902.walshPotential_def`,
  `Papers.arxiv_2501_00902.walshPotential_eq_nodalPolyComplex_div`,
  `Papers.arxiv_2501_00902.walshPotential_node_eq_zero`,
  `Papers.arxiv_2501_00902.walshPotential_eq_zero_iff`,
  `Papers.arxiv_2501_00902.walshPotential_ne_zero`,
  `Papers.arxiv_2501_00902.walshPotential_div_eq_hermiteWeight_div`: Walsh potential function and
  API.
* `Papers.arxiv_2501_00902.walsh_hermite_contourIntegral_eq`,
  `Papers.arxiv_2501_00902.walsh_hermite_contourIntegral_general_eq`: Cauchy–Hermite contour
  integral formulas (finite-pole and general degree-deficient forms).
* `Papers.arxiv_2501_00902.norm_sub_rational_le_of_walsh_contourIntegral`,
  `Papers.arxiv_2501_00902.ratBestError_le_of_hermite_contourIntegral`,
  `Papers.arxiv_2501_00902.ratBestError_le_of_walsh_contourIntegral`: pointwise and uniform
  minimax error upper bounds from the contour integral identity.
* `Papers.arxiv_2501_00902.contour_orthogonality_iff_eval_zero`: equivalence between $n$-moment
  contour orthogonality against injective nodes `η : Fin n → ℂ` and vanishing on `η`.
* `Papers.arxiv_2501_00902.walsh_squared_contourIntegral_of_orthogonality`,
  `Papers.arxiv_2501_00902.ratBestError_le_sq_of_walsh_orthogonality`: squared-potential integral
  identity and squared $\varepsilon^2$ rational minimax error bound from contour orthogonality.
* `Papers.arxiv_2501_00902.walsh_two_n_plus_one_squaring_witness`,
  `Papers.arxiv_2501_00902.pade_sqrt_rho_squared_witness`,
  `Papers.arxiv_2501_00902.pade_sqrt_rho_squared_closedBall_witness`: concrete squaring and
  $\rho^2$ Padé witnesses.

## Source correspondence

In `p.tex` (`arXiv:2501.00902`, lines 161–199):

* Eq. (1) (`p.tex` lines 168–169) — `Papers.arxiv_2501_00902.walshPotential`.
* Eq. (2) (`p.tex` lines 172–182) — `Papers.arxiv_2501_00902.walsh_hermite_contourIntegral_eq`,
  `Papers.arxiv_2501_00902.walsh_hermite_contourIntegral_general_eq`.
* Absolute-value bound (`p.tex` lines 190–191) —
  `Papers.arxiv_2501_00902.norm_sub_rational_le_of_walsh_contourIntegral`,
  `Papers.arxiv_2501_00902.ratBestError_le_of_hermite_contourIntegral`,
  `Papers.arxiv_2501_00902.ratBestError_le_of_walsh_contourIntegral`.
* Orthogonality cancellation and Gonchar–Stahl $\rho^2$ squaring (`p.tex` lines 184–198) —
  `Papers.arxiv_2501_00902.contour_orthogonality_iff_eval_zero`,
  `Papers.arxiv_2501_00902.walsh_squared_contourIntegral_of_orthogonality`,
  `Papers.arxiv_2501_00902.ratBestError_le_sq_of_walsh_orthogonality`,
  `Papers.arxiv_2501_00902.walsh_two_n_plus_one_squaring_witness`,
  `Papers.arxiv_2501_00902.pade_sqrt_rho_squared_witness`,
  `Papers.arxiv_2501_00902.pade_sqrt_rho_squared_closedBall_witness`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory Metric Polynomial Set
open scoped Interval Real

namespace Papers.arxiv_2501_00902

/-! ### 1. Walsh Potential Function $\phi$ -/

section WalshPotential

/-- The **Walsh potential function**
$\phi(z) = \prod_{k=0}^n (z - z_k) / \prod_{k=1}^n (z - \pi_k)$ generated by `n + 1`
interpolation nodes `z_nodes : Fin (n + 1) → ℂ` and `n` poles `poles : Fin n → ℂ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def walshPotential
    {n : ℕ} (z_nodes : Fin (n + 1) → ℂ) (poles : Fin n → ℂ) (z : ℂ) : ℂ :=
  (∏ k : Fin (n + 1), (z - z_nodes k)) / (∏ k : Fin n, (z - poles k))

/-- Definitional formula for `walshPotential`. -/
theorem walshPotential_def {n : ℕ} (z_nodes : Fin (n + 1) → ℂ) (poles : Fin n → ℂ)
    (z : ℂ) :
    walshPotential z_nodes poles z =
      (∏ k : Fin (n + 1), (z - z_nodes k)) / (∏ k : Fin n, (z - poles k)) :=
  rfl

/-- `walshPotential` as the quotient of the nodal polynomials at `z_nodes` and `poles`. -/
theorem walshPotential_eq_nodalPolyComplex_div {n : ℕ} (z_nodes : Fin (n + 1) → ℂ)
    (poles : Fin n → ℂ) (z : ℂ) :
    walshPotential z_nodes poles z =
      (nodalPolyComplex z_nodes).eval z / (nodalPolyComplex poles).eval z := by
  simp only [walshPotential_def, nodalPolyComplex_eval]

/-- The Walsh potential `walshPotential z_nodes poles` vanishes at every interpolation node
`z_nodes k` (under Lean's totalized division `0 / 0 = 0` even if a pole coincides with a node). -/
@[simp] theorem walshPotential_node_eq_zero {n : ℕ} (z_nodes : Fin (n + 1) → ℂ)
    (poles : Fin n → ℂ) (k : Fin (n + 1)) :
    walshPotential z_nodes poles (z_nodes k) = 0 := by
  rw [walshPotential_def, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (z_nodes k)), zero_div]

/-- Under Lean's totalized division, `walshPotential z_nodes poles z = 0` if and only if `z` hits
an interpolation node or a pole. -/
theorem walshPotential_eq_zero_iff {n : ℕ} (z_nodes : Fin (n + 1) → ℂ) (poles : Fin n → ℂ)
    (z : ℂ) :
    walshPotential z_nodes poles z = 0 ↔ (∃ k, z = z_nodes k) ∨ (∃ j, z = poles j) := by
  rw [walshPotential_def, div_eq_zero_iff, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- If `z` avoids every interpolation node and every pole, then
`walshPotential z_nodes poles z ≠ 0`. -/
theorem walshPotential_ne_zero {n : ℕ} {z_nodes : Fin (n + 1) → ℂ} {poles : Fin n → ℂ} {z : ℂ}
    (hz_nodes : ∀ k, z ≠ z_nodes k) (hpoles : ∀ j, z ≠ poles j) :
    walshPotential z_nodes poles z ≠ 0 := by
  rw [ne_eq, walshPotential_eq_zero_iff]
  rintro (⟨k, rfl⟩ | ⟨j, rfl⟩)
  · exact hz_nodes k rfl
  · exact hpoles j rfl

/-- When `q = C c * nodalPolyComplex poles` with `c ≠ 0`, the ratio of Walsh potentials equals the
ratio of the corresponding `q₂ = 1` generalized Hermite weights. -/
theorem walshPotential_div_eq_hermiteWeight_div {n : ℕ} (z_nodes : Fin (n + 1) → ℂ)
    (poles : Fin n → ℂ) {q : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (hq : q = C c * nodalPolyComplex poles) (z t : ℂ) :
    walshPotential z_nodes poles z / walshPotential z_nodes poles t =
      hermiteWeight z_nodes q 1 z / hermiteWeight z_nodes q 1 t := by
  rw [walshPotential_eq_nodalPolyComplex_div, walshPotential_eq_nodalPolyComplex_div,
    hermiteWeight_one_right, hermiteWeight_one_right, hq]
  simp only [eval_mul, eval_C]
  have hc_div : ∀ a b : ℂ, a / (c * b) = (a / b) / c := fun a b ↦ by
    rw [div_mul_eq_div_div, div_right_comm]
  rw [hc_div, hc_div, div_div_div_cancel_right₀ hc]

end WalshPotential

/-! ### 2. Cauchy–Hermite Contour Integral (Eq. (2)) -/

section CauchyHermiteIntegral

/-- **General Cauchy–Hermite contour integral identity (arbitrary denominator degree)**: for `f`
holomorphic on an open set `U`, a closed piecewise-`C¹` curve `γ` on `uIcc a b` inside `U` and
null-homologous in `U`, injective nodes `z_nodes : Fin (n + 1) → ℂ` in `U` avoiding `γ` with
winding number `1`, polynomials `p, q : ℂ[X]` with `p.natDegree ≤ n` (allowing `q.natDegree < n`
when poles lie at infinity) satisfying `f (z_nodes k) * q.eval (z_nodes k) = p.eval (z_nodes k)`,
and `z ∈ U` off `γ` with winding number `1` and `q.eval z ≠ 0`, `f z - p.eval z / q.eval z`
equals the `(2πi)⁻¹`-normalized contour integral of
`(φ z / φ (γ t)) * (f (γ t) / (γ t - z))`, where `φ w = (nodalPolyComplex z_nodes).eval w /
q.eval w`. -/
theorem walsh_hermite_contourIntegral_general_eq {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {z_nodes : Fin (n + 1) → ℂ} (hz_inj : Function.Injective z_nodes)
    (hz_U : ∀ k, z_nodes k ∈ U)
    (hwind_nodes : ∀ k, TauCeti.Contour.windingNumber γ a b (z_nodes k) = 1)
    (hoff_nodes : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ z_nodes k)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n)
    (hinterp : ∀ k, f (z_nodes k) * q.eval (z_nodes k) = p.eval (z_nodes k))
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1) (hqz : q.eval z ≠ 0) :
    let φ : ℂ → ℂ := fun w ↦ (nodalPolyComplex z_nodes).eval w / q.eval w
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t • ((φ z / φ (γ t)) * (f (γ t) / (γ t - z))) :=
  sub_rational_eq_contourIntegral_hermite_n_plus_one hU hf hγ hγU hclosed hnull hz_inj hz_U hp
    hinterp hwind_nodes hoff_nodes hzU hz_off hwind_z hqz

/-- **Cauchy–Hermite contour integral identity (finite-pole Walsh potential form)**: when
`q = C c * nodalPolyComplex poles` with `c ≠ 0`, `z` avoids every pole, and `γ` avoids every
pole on `uIcc a b`, the Cauchy–Hermite error formula takes the Walsh potential form
`f z - p.eval z / q.eval z = (2 * Real.pi * I)⁻¹ * ∫ t in a..b, deriv γ t •
((walshPotential z_nodes poles z / walshPotential z_nodes poles (γ t)) * (f (γ t) / (γ t - z)))`.
-/
theorem walsh_hermite_contourIntegral_eq {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {z_nodes : Fin (n + 1) → ℂ} (hz_inj : Function.Injective z_nodes)
    (hz_U : ∀ k, z_nodes k ∈ U)
    (hwind_nodes : ∀ k, TauCeti.Contour.windingNumber γ a b (z_nodes k) = 1)
    (hoff_nodes : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ z_nodes k)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (poles : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0)
    (hq : q = C c * nodalPolyComplex poles)
    (hinterp : ∀ k, f (z_nodes k) * q.eval (z_nodes k) = p.eval (z_nodes k))
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hpoles_z : ∀ j, z ≠ poles j) (hpoles_off : ∀ j, ∀ t ∈ uIcc a b, γ t ≠ poles j) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          ((walshPotential z_nodes poles z / walshPotential z_nodes poles (γ t)) *
            (f (γ t) / (γ t - z))) := by
  have hqz : q.eval z ≠ 0 := by
    rw [hq, eval_mul, eval_C]
    exact mul_ne_zero hc (nodalPolyComplex_eval_ne_zero hpoles_z)
  have hgen := walsh_hermite_contourIntegral_general_eq hU hf hγ hγU hclosed hnull hz_inj hz_U
    hwind_nodes hoff_nodes hp hinterp hzU hz_off hwind_z hqz
  dsimp only at hgen
  refine hgen.trans (congrArg _ (intervalIntegral.integral_congr fun t ht ↦ ?_))
  have hωp_z : (nodalPolyComplex poles).eval z ≠ 0 := nodalPolyComplex_eval_ne_zero hpoles_z
  have hωp_t : (nodalPolyComplex poles).eval (γ t) ≠ 0 :=
    nodalPolyComplex_eval_ne_zero fun j ↦ hpoles_off j t ht
  have hωn_t : (nodalPolyComplex z_nodes).eval (γ t) ≠ 0 :=
    nodalPolyComplex_eval_ne_zero fun k ↦ hoff_nodes k t ht
  congr 2
  rw [walshPotential_eq_nodalPolyComplex_div, walshPotential_eq_nodalPolyComplex_div, hq]
  simp only [eval_mul, eval_C]
  field_simp [hc, hωp_z, hωp_t, hωn_t]

end CauchyHermiteIntegral

/-! ### 3. Absolute-Value Upper Bounds from Eq. (2) -/

section AbsoluteValueBounds

private lemma norm_inv_two_pi_I :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

private lemma norm_contour_kernel_integral_le {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) {K : Set ℂ} {f φ : ℂ → ℂ}
    {ε M_f δ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ)
    (hφ_le : ∀ z ∈ K, ∀ t ∈ uIcc a b, ‖φ z / φ (γ t)‖ ≤ ε)
    (hf_le : ∀ t ∈ uIcc a b, ‖f (γ t)‖ ≤ M_f)
    (hδ_le : ∀ z ∈ K, ∀ t ∈ uIcc a b, δ ≤ ‖γ t - z‖)
    {z : ℂ} (hz : z ∈ K) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ t in a..b, deriv γ t • ((φ z / φ (γ t)) * (f (γ t) / (γ t - z)))‖ ≤
      (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε := by
  have hM_nn : 0 ≤ M_f := (norm_nonneg _).trans (hf_le a left_mem_uIcc)
  have hint_bound : IntervalIntegrable (fun t ↦ ‖deriv γ t‖ * (ε * (M_f / δ))) volume a b :=
    hγ.intervalIntegrable_deriv.norm.mul_const (ε * (M_f / δ))
  have hpt : ∀ᵐ t ∂volume, t ∈ Set.Ioc a b →
      ‖deriv γ t • ((φ z / φ (γ t)) * (f (γ t) / (γ t - z)))‖ ≤
        ‖deriv γ t‖ * (ε * (M_f / δ)) := by
    refine ae_of_all _ fun t ht ↦ ?_
    have ht_uIcc : t ∈ uIcc a b := uIcc_of_le hab ▸ Ioc_subset_Icc_self ht
    simp only [norm_smul, norm_mul, norm_div]
    have hfrac : ‖f (γ t)‖ / ‖γ t - z‖ ≤ M_f / δ :=
      div_le_div₀ hM_nn (hf_le t ht_uIcc) hδ_pos (hδ_le z hz t ht_uIcc)
    have hphi : ‖φ z‖ / ‖φ (γ t)‖ ≤ ε := by
      simpa only [norm_div] using hφ_le z hz t ht_uIcc
    have hprod : (‖φ z‖ / ‖φ (γ t)‖) * (‖f (γ t)‖ / ‖γ t - z‖) ≤ ε * (M_f / δ) :=
      mul_le_mul hphi hfrac (div_nonneg (norm_nonneg _) (norm_nonneg _)) hε
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  have hle_int := (intervalIntegral.norm_integral_le_of_norm_le hab hpt hint_bound).trans_eq
    (intervalIntegral.integral_mul_const (ε * (M_f / δ)) (fun t ↦ ‖deriv γ t‖))
  rw [norm_mul, norm_inv_two_pi_I]
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ t in a..b, deriv γ t • ((φ z / φ (γ t)) * (f (γ t) / (γ t - z)))‖
        ≤ (2 * Real.pi)⁻¹ * ((∫ t in a..b, ‖deriv γ t‖) * (ε * (M_f / δ))) :=
      mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le))
    _ = (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε := by ring

private lemma nonneg_contour_const {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    {ε M_f δ : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M_f) (hδ_pos : 0 < δ) :
    0 ≤ (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε := by
  have hpi_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le)
  have hlen_nn : 0 ≤ ∫ t in a..b, ‖deriv γ t‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg hpi_nn (div_nonneg hM hδ_pos.le)) hlen_nn) hε

/-- **Pointwise absolute-value upper bound from the Walsh contour integral**: for `a ≤ b` under
the hypotheses of `walsh_hermite_contourIntegral_eq`, taking norms inside the Cauchy–Hermite
contour integral yields `‖f z - p.eval z / q.eval z‖ ≤ (2 * Real.pi)⁻¹ * ∫ t in a..b,
‖deriv γ t‖ * (‖walshPotential z_nodes poles z / walshPotential z_nodes poles (γ t)‖ *
(‖f (γ t)‖ / ‖γ t - z‖))`. -/
theorem norm_sub_rational_le_of_walsh_contourIntegral {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {z_nodes : Fin (n + 1) → ℂ} (hz_inj : Function.Injective z_nodes)
    (hz_U : ∀ k, z_nodes k ∈ U)
    (hwind_nodes : ∀ k, TauCeti.Contour.windingNumber γ a b (z_nodes k) = 1)
    (hoff_nodes : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ z_nodes k)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (poles : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0)
    (hq : q = C c * nodalPolyComplex poles)
    (hinterp : ∀ k, f (z_nodes k) * q.eval (z_nodes k) = p.eval (z_nodes k))
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hpoles_z : ∀ j, z ≠ poles j) (hpoles_off : ∀ j, ∀ t ∈ uIcc a b, γ t ≠ poles j) :
    ‖f z - p.eval z / q.eval z‖ ≤
      (2 * Real.pi)⁻¹ *
        ∫ t in a..b, ‖deriv γ t‖ *
          (‖walshPotential z_nodes poles z / walshPotential z_nodes poles (γ t)‖ *
            (‖f (γ t)‖ / ‖γ t - z‖)) := by
  have heq := walsh_hermite_contourIntegral_eq hU hf hγ hγU hclosed hnull hz_inj hz_U hwind_nodes
    hoff_nodes hp poles hc hq hinterp hzU hz_off hwind_z hpoles_z hpoles_off
  rw [heq, norm_mul, norm_inv_two_pi_I]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le))
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [norm_smul, norm_mul, norm_div]

/-- **Uniform minimax bound from the general Cauchy–Hermite contour integral**: if
`p, q : ℂ[X]` have degree at most `n` (`q ≠ 0`, pole-free on `K`) and interpolate `f` at `z_nodes`,
and if on `K × uIcc a b` (`a ≤ b`) the potential ratio `φ z / φ (γ t)` is bounded by `ε ≥ 0`
(with `φ w = (nodalPolyComplex z_nodes).eval w / q.eval w`), `‖f (γ t)‖ ≤ M_f`, and
`0 < δ ≤ ‖γ t - z‖`, then
`ratBestError K n f ≤ (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε`. -/
theorem ratBestError_le_of_hermite_contourIntegral {U K : Set ℂ} (hU : IsOpen U) (hK_sub : K ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {z_nodes : Fin (n + 1) → ℂ} (hz_inj : Function.Injective z_nodes)
    (hz_U : ∀ k, z_nodes k ∈ U)
    (hwind_nodes : ∀ k, TauCeti.Contour.windingNumber γ a b (z_nodes k) = 1)
    (hoff_nodes : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ z_nodes k)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hq0 : q ≠ 0)
    (hqK : ∀ z ∈ K, q.eval z ≠ 0)
    (hinterp : ∀ k, f (z_nodes k) * q.eval (z_nodes k) = p.eval (z_nodes k))
    (hK_off : ∀ z ∈ K, ∀ t ∈ uIcc a b, γ t ≠ z)
    (hK_wind : ∀ z ∈ K, TauCeti.Contour.windingNumber γ a b z = 1)
    {ε M_f δ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ)
    (hφ_le : ∀ z ∈ K, ∀ t ∈ uIcc a b,
      ‖((nodalPolyComplex z_nodes).eval z / q.eval z) /
        ((nodalPolyComplex z_nodes).eval (γ t) / q.eval (γ t))‖ ≤ ε)
    (hf_le : ∀ t ∈ uIcc a b, ‖f (γ t)‖ ≤ M_f)
    (hδ_le : ∀ z ∈ K, ∀ t ∈ uIcc a b, δ ≤ ‖γ t - z‖) :
    ratBestError K n f ≤
      (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε := by
  have hM_nn : 0 ≤ M_f := (norm_nonneg _).trans (hf_le a left_mem_uIcc)
  refine (ratBestError_le_of_rat p q hp hq hq0 hqK).trans (supNormOn_le (fun z hz ↦ ?_)
    (nonneg_contour_const hab hε hM_nn hδ_pos))
  have heq := walsh_hermite_contourIntegral_general_eq hU hf hγ hγU hclosed hnull hz_inj hz_U
    hwind_nodes hoff_nodes hp hinterp (hK_sub hz) (hK_off z hz) (hK_wind z hz) (hqK z hz)
  dsimp only at heq
  rw [heq]
  exact norm_contour_kernel_integral_le hab hγ hε hδ_pos hφ_le hf_le hδ_le hz

/-- **Uniform minimax bound from the Walsh potential contour integral**: when
`q = C c * nodalPolyComplex poles` (`c ≠ 0`), `φ = walshPotential z_nodes poles`, and on
`K × uIcc a b` (`a ≤ b`) we have `‖φ z / φ (γ t)‖ ≤ ε` (`0 ≤ ε`), `‖f (γ t)‖ ≤ M_f`, and
`0 < δ ≤ ‖γ t - z‖`, then
`ratBestError K n f ≤ (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε`. -/
theorem ratBestError_le_of_walsh_contourIntegral {U K : Set ℂ} (hU : IsOpen U) (hK_sub : K ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {z_nodes : Fin (n + 1) → ℂ} (hz_inj : Function.Injective z_nodes)
    (hz_U : ∀ k, z_nodes k ∈ U)
    (hwind_nodes : ∀ k, TauCeti.Contour.windingNumber γ a b (z_nodes k) = 1)
    (hoff_nodes : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ z_nodes k)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (poles : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0)
    (hq : q = C c * nodalPolyComplex poles)
    (hinterp : ∀ k, f (z_nodes k) * q.eval (z_nodes k) = p.eval (z_nodes k))
    (hK_off : ∀ z ∈ K, ∀ t ∈ uIcc a b, γ t ≠ z)
    (hK_wind : ∀ z ∈ K, TauCeti.Contour.windingNumber γ a b z = 1)
    (hK_poles : ∀ z ∈ K, ∀ j, z ≠ poles j)
    {ε M_f δ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ)
    (hφ_le : ∀ z ∈ K, ∀ t ∈ uIcc a b,
      ‖walshPotential z_nodes poles z / walshPotential z_nodes poles (γ t)‖ ≤ ε)
    (hf_le : ∀ t ∈ uIcc a b, ‖f (γ t)‖ ≤ M_f)
    (hδ_le : ∀ z ∈ K, ∀ t ∈ uIcc a b, δ ≤ ‖γ t - z‖) :
    ratBestError K n f ≤
      (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε := by
  have hq_deg : q.natDegree ≤ n := by
    rw [hq]
    exact (natDegree_C_mul_le c (nodalPolyComplex poles)).trans (by simp)
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact mul_ne_zero (C_ne_zero.mpr hc) (nodalPolyComplex_ne_zero poles)
  have hqK : ∀ z ∈ K, q.eval z ≠ 0 := fun z hz ↦ by
    rw [hq, eval_mul, eval_C]
    exact mul_ne_zero hc (nodalPolyComplex_eval_ne_zero (hK_poles z hz))
  refine ratBestError_le_of_hermite_contourIntegral hU hK_sub hf hab hγ hγU hclosed hnull hz_inj
    hz_U hwind_nodes hoff_nodes hp hq_deg hq0 hqK hinterp hK_off hK_wind hε hδ_pos ?_ hf_le hδ_le
  intro z hz t ht
  have hwt := walshPotential_div_eq_hermiteWeight_div z_nodes poles hc hq z (γ t)
  simp only [hermiteWeight_one_right] at hwt
  rw [← hwt]
  exact hφ_le z hz t ht

end AbsoluteValueBounds

/-! ### 4. Contour Orthogonality Cancellation and $\rho^2$ Squaring -/

section OrthogonalityAndSquaring

private lemma deriv_nodalPolyComplex_eval_ne_zero {n : ℕ} {η : Fin n → ℂ}
    (hη_inj : Function.Injective η) (k : Fin n) :
    deriv (fun w ↦ (nodalPolyComplex η).eval w) (η k) ≠ 0 := by
  let Q : ℂ[X] := ∏ i ∈ Finset.univ.erase k, (X - C (η i))
  have hfac : ∀ w : ℂ, (nodalPolyComplex η).eval w = (w - η k) * Q.eval w := fun w ↦ by
    rw [nodalPolyComplex_eval, ← Finset.mul_prod_erase Finset.univ (fun i ↦ w - η i)
      (Finset.mem_univ k)]
    simp [Q, eval_prod]
  have hQ_deriv : HasDerivAt (fun w ↦ Q.eval w) (deriv (fun w ↦ Q.eval w) (η k)) (η k) :=
    Q.differentiableAt.hasDerivAt
  have hmul_deriv : HasDerivAt (fun w ↦ (w - η k) * Q.eval w)
      (1 * Q.eval (η k) + (η k - η k) * deriv (fun w ↦ Q.eval w) (η k)) (η k) :=
    ((hasDerivAt_id (η k)).sub_const (η k)).mul hQ_deriv
  have hω_deriv : HasDerivAt (fun w ↦ (nodalPolyComplex η).eval w) (Q.eval (η k)) (η k) := by
    have hsimp :
        1 * Q.eval (η k) + (η k - η k) * deriv (fun w ↦ Q.eval w) (η k) = Q.eval (η k) := by
      ring
    rw [hsimp] at hmul_deriv
    exact hmul_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall hfac)
  rw [hω_deriv.deriv]
  simp only [Q, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_ne_zero_iff, Finset.mem_erase,
    ne_eq, and_imp]
  intro i hik _ hsub
  exact hik (hη_inj (sub_eq_zero.mp hsub).symm)

/-- **Contour orthogonality cancellation equivalence**: for `h` holomorphic on an open set `U`, a
closed piecewise-`C¹` curve `γ` inside `U` and null-homologous in `U`, and injective nodes
`η : Fin n → ℂ` inside `U` avoiding `γ` with `windingNumber γ a b (η k) = 1`, `h` is orthogonal
against all moments `(γ t) ^ j / (nodalPolyComplex η).eval (γ t)` (`j : Fin n`) if and only if
`h` vanishes at every node `η k`. -/
theorem contour_orthogonality_iff_eval_zero {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {η : Fin n → ℂ} (hη_inj : Function.Injective η) (hηU : ∀ k, η k ∈ U)
    (hη_off : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ η k)
    (hη_wind : ∀ k, TauCeti.Contour.windingNumber γ a b (η k) = 1) :
    (∀ j : Fin n,
      ∫ t in a..b, deriv γ t • ((γ t) ^ (j : ℕ) * h (γ t) / (nodalPolyComplex η).eval (γ t)) =
        0) ↔
      ∀ k : Fin n, h (η k) = 0 := by
  classical
  let ω : ℂ → ℂ := fun w ↦ (nodalPolyComplex η).eval w
  let S : Finset ℂ := Finset.univ.image η
  let C : TauCeti.Contour.Cycle :=
    FreeAbelianGroup.of (TauCeti.Contour.PiecewiseC1ClosedCurve.of γ hγ hclosed)
  have hω_an : ∀ w : ℂ, AnalyticAt ℂ ω w := fun w ↦
    (nodalPolyComplex η).differentiable.differentiableOn.analyticOnNhd isOpen_univ w trivial
  have hω_deriv : ∀ k : Fin n, deriv ω (η k) ≠ 0 :=
    fun k ↦ deriv_nodalPolyComplex_eval_ne_zero hη_inj k
  have hCU : TauCeti.Contour.Cycle.IsIn C U :=
    (TauCeti.Contour.Cycle.isIn_of_raw_iff γ hγ hclosed U).2 hγU
  have hnull_C : TauCeti.Contour.Cycle.IsNullHomologous C U :=
    (TauCeti.Contour.Cycle.isNullHomologous_of_raw_iff γ hγ hclosed U).2 hnull
  have hS_off : ∀ s ∈ S, s ∉ TauCeti.Contour.Cycle.trace C := by
    intro s hs htr
    rw [TauCeti.Contour.Cycle.trace_of_raw] at htr
    rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩
    rcases htr with ⟨t, ht, htk⟩
    exact hη_off k t ht htk
  have hmoment : ∀ j : Fin n,
      (∫ t in a..b, deriv γ t • ((γ t) ^ (j : ℕ) * h (γ t) / ω (γ t))) =
        2 * (Real.pi : ℂ) * Complex.I *
          ∑ k : Fin n, (h (η k) / deriv ω (η k)) * (η k) ^ (j : ℕ) := by
    intro j
    let g : ℂ → ℂ := fun w ↦ w ^ (j : ℕ) * h w / ω w
    have hg_diff : DifferentiableOn ℂ g (U \ (↑S : Set ℂ)) := by
      intro w hw
      have hw_ne : ∀ k, w ≠ η k := fun k hwk ↦
        hw.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hwk.symm⟩))
      have hnum : DifferentiableWithinAt ℂ (fun w ↦ w ^ (j : ℕ) * h w) (U \ (↑S : Set ℂ)) w :=
        (((differentiableOn_id.pow (j : ℕ)).mul hh) w hw.1).mono sdiff_subset
      have hden : DifferentiableWithinAt ℂ ω (U \ (↑S : Set ℂ)) w :=
        (nodalPolyComplex η).differentiableAt.differentiableWithinAt
      exact hnum.div hden (nodalPolyComplex_eval_ne_zero hw_ne)
    have hg_mero : ∀ s ∈ S, s ∈ U → MeromorphicAt g s := by
      intro s _ hsU
      have hnum_an : AnalyticAt ℂ (fun w ↦ w ^ (j : ℕ) * h w) s :=
        (analyticAt_id.pow (j : ℕ)).mul (hh.analyticOnNhd hU s hsU)
      exact hnum_an.meromorphicAt.fun_div (hω_an s).meromorphicAt
    have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
      hU hg_diff hg_mero hCU hS_off hnull_C
    rw [TauCeti.Contour.Cycle.integral_of_raw] at hres
    refine hres.trans (congrArg _ ?_)
    rw [Finset.sum_image (fun x _ y _ hxy ↦ hη_inj hxy)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw, hη_wind k, one_mul]
    have hnum_an : AnalyticAt ℂ (fun w ↦ w ^ (j : ℕ) * h w) (η k) :=
      (analyticAt_id.pow (j : ℕ)).mul (hh.analyticOnNhd hU (η k) (hηU k))
    have hω0 : ω (η k) = 0 := (nodalPolyComplex_eval_eq_zero_iff η (η k)).mpr ⟨k, rfl⟩
    have hres_k := TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hnum_an (hω_an (η k)) hω0
      (hω_deriv k)
    change TauCeti.Contour.residue g (η k) = (h (η k) / deriv ω (η k)) * (η k) ^ (j : ℕ)
    rw [show g = fun w ↦ (w ^ (j : ℕ) * h w) / ω w from rfl, hres_k]
    ring
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  constructor
  · intro horth
    let v : Fin n → ℂ := fun k ↦ h (η k) / deriv ω (η k)
    have hvec : Matrix.vecMul v (Matrix.vandermonde η) = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
      have hj := horth j
      rw [hmoment j, mul_eq_zero] at hj
      exact hj.resolve_left hpi
    have hv : v = 0 := Matrix.eq_zero_of_vecMul_eq_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr hη_inj) hvec
    intro k
    have hvk : v k = 0 := congrFun hv k
    exact (div_eq_zero_iff.mp hvk).resolve_right (hω_deriv k)
  · intro hz j
    rw [hmoment j]
    simp [hz]

/-- **Walsh–Gonchar–Stahl $\rho^2$ squared-potential contour integral**: if `p, q : ℂ[X]` have
degree at most `n`, `f w * q.eval w - p.eval w = (nodalPolyComplex ζ₁).eval w * h w` on `U` with
`h` holomorphic on `U`, and `h` satisfies `n`-moment contour orthogonality against injective
secondary nodes `ζ₂ : Fin n → ℂ` inside `U` (disjoint from `ζ₁` and enclosed by `γ`), then `h`
vanishes on `ζ₂` and the Cauchy–Hermite error representation upgrades to the squared-potential
integral with `φ₁ w = (nodalPolyComplex ζ₁).eval w / q.eval w` and
`φ₂ w = (nodalPolyComplex ζ₂).eval w / q.eval w`. -/
theorem walsh_squared_contourIntegral_of_orthogonality {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ₁ : Fin (n + 1) → ℂ} (hζ₁_inj : Function.Injective ζ₁) (hζ₁U : ∀ k, ζ₁ k ∈ U)
    (hwind_ζ₁ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ₁ k) = 1)
    (hoff_ζ₁ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ₁ k)
    {ζ₂ : Fin n → ℂ} (hζ₂_inj : Function.Injective ζ₂) (hζ₂U : ∀ k, ζ₂ k ∈ U)
    (hwind_ζ₂ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ₂ k) = 1)
    (hoff_ζ₂ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ₂ k)
    (hdisj : ∀ i j, ζ₁ i ≠ ζ₂ j)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U)
    (hfactor : ∀ w ∈ U, f w * q.eval w - p.eval w = (nodalPolyComplex ζ₁).eval w * h w)
    (horth : ∀ j : Fin n,
      ∫ t in a..b, deriv γ t • ((γ t) ^ (j : ℕ) * h (γ t) / (nodalPolyComplex ζ₂).eval (γ t)) =
        0)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1) (hqz : q.eval z ≠ 0) :
    let φ₁ : ℂ → ℂ := fun w ↦ (nodalPolyComplex ζ₁).eval w / q.eval w
    let φ₂ : ℂ → ℂ := fun w ↦ (nodalPolyComplex ζ₂).eval w / q.eval w
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t • ((φ₁ z / φ₁ (γ t)) * (φ₂ z / φ₂ (γ t)) * (f (γ t) / (γ t - z)))
      := by
  have hh_zero : ∀ k : Fin n, h (ζ₂ k) = 0 :=
    (contour_orthogonality_iff_eval_zero hU hh hγ hγU hclosed hnull hζ₂_inj hζ₂U hoff_ζ₂
      hwind_ζ₂).mp horth
  let e : Fin (2 * n + 1) ≃ Fin (n + 1) ⊕ Fin n :=
    (finCongr (by omega : 2 * n + 1 = (n + 1) + n)).trans finSumFinEquiv.symm
  let ζ : Fin (2 * n + 1) → ℂ := Sum.elim ζ₁ ζ₂ ∘ e
  have hζ_inj : Function.Injective ζ := by
    intro k₁ k₂ hk
    apply e.injective
    rcases h₁ : e k₁ with i₁ | j₁ <;> rcases h₂ : e k₂ with i₂ | j₂
    · simp only [ζ, Function.comp_apply, h₁, h₂, Sum.elim_inl] at hk
      rw [hζ₁_inj hk]
    · simp only [ζ, Function.comp_apply, h₁, h₂, Sum.elim_inl, Sum.elim_inr] at hk
      exact False.elim (hdisj i₁ j₂ hk)
    · simp only [ζ, Function.comp_apply, h₁, h₂, Sum.elim_inr, Sum.elim_inl] at hk
      exact False.elim (hdisj i₂ j₁ hk.symm)
    · simp only [ζ, Function.comp_apply, h₁, h₂, Sum.elim_inr] at hk
      rw [hζ₂_inj hk]
  have hζU : ∀ k : Fin (2 * n + 1), ζ k ∈ U := fun k ↦ by
    rcases h₁ : e k with i | j <;> simp [ζ, h₁, hζ₁U, hζ₂U]
  have hwind_ζ : ∀ k : Fin (2 * n + 1), TauCeti.Contour.windingNumber γ a b (ζ k) = 1 :=
    fun k ↦ by rcases h₁ : e k with i | j <;> simp [ζ, h₁, hwind_ζ₁, hwind_ζ₂]
  have hoff_ζ : ∀ k : Fin (2 * n + 1), ∀ t ∈ uIcc a b, γ t ≠ ζ k := fun k t ht ↦ by
    rcases h₁ : e k with i | j
    · simpa [ζ, h₁] using hoff_ζ₁ i t ht
    · simpa [ζ, h₁] using hoff_ζ₂ j t ht
  have hinterp : ∀ k : Fin (2 * n + 1), f (ζ k) * q.eval (ζ k) = p.eval (ζ k) := fun k ↦ by
    rw [← sub_eq_zero]
    rcases h₁ : e k with i | j
    · simp only [ζ, Function.comp_apply, h₁, Sum.elim_inl]
      rw [hfactor (ζ₁ i) (hζ₁U i)]
      have hω0 : (nodalPolyComplex ζ₁).eval (ζ₁ i) = 0 :=
        (nodalPolyComplex_eval_eq_zero_iff ζ₁ (ζ₁ i)).mpr ⟨i, rfl⟩
      rw [hω0, zero_mul]
    · simp only [ζ, Function.comp_apply, h₁, Sum.elim_inr]
      rw [hfactor (ζ₂ j) (hζ₂U j), hh_zero j, mul_zero]
  have hprod : ∀ w : ℂ,
      (nodalPolyComplex ζ).eval w = (nodalPolyComplex ζ₁).eval w * (nodalPolyComplex ζ₂).eval w :=
    fun w ↦ by
      simp only [nodalPolyComplex_eval, ζ, Function.comp_apply]
      rw [Fintype.prod_equiv e _ (fun s ↦ w - Sum.elim ζ₁ ζ₂ s) (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      simp
  have h2n := sub_rational_eq_contourIntegral_hermite_two_n_plus_one hU hf hγ hγU hclosed hnull
    hζ_inj hζU hp hq hinterp hwind_ζ hoff_ζ hzU hz_off hwind_z hqz
  refine h2n.trans (congrArg _ (intervalIntegral.integral_congr fun t _ ↦ ?_))
  dsimp only
  congr 2
  rw [hprod z, hprod (γ t), sq, sq, ← div_mul_div_comm _ (q.eval z),
    ← div_mul_div_comm _ (q.eval (γ t))]
  exact (div_mul_div_comm _ _ _ _).symm

/-- **Squared $\varepsilon^2$ rational minimax upper bound from contour orthogonality**: under the
orthogonality hypotheses of `walsh_squared_contourIntegral_of_orthogonality` across `z ∈ K`, if
`‖φ₁ z / φ₁ (γ t)‖ ≤ ε` and `‖φ₂ z / φ₂ (γ t)‖ ≤ ε` (`0 ≤ ε`), `‖f (γ t)‖ ≤ M_f`, and
`0 < δ ≤ ‖γ t - z‖` on `K × uIcc a b` (`a ≤ b`), then
`ratBestError K n f ≤ (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε ^ 2`. -/
theorem ratBestError_le_sq_of_walsh_orthogonality {U K : Set ℂ} (hU : IsOpen U) (hK_sub : K ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ₁ : Fin (n + 1) → ℂ} (hζ₁_inj : Function.Injective ζ₁) (hζ₁U : ∀ k, ζ₁ k ∈ U)
    (hwind_ζ₁ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ₁ k) = 1)
    (hoff_ζ₁ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ₁ k)
    {ζ₂ : Fin n → ℂ} (hζ₂_inj : Function.Injective ζ₂) (hζ₂U : ∀ k, ζ₂ k ∈ U)
    (hwind_ζ₂ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ₂ k) = 1)
    (hoff_ζ₂ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ₂ k)
    (hdisj : ∀ i j, ζ₁ i ≠ ζ₂ j)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hq0 : q ≠ 0)
    (hqK : ∀ z ∈ K, q.eval z ≠ 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U)
    (hfactor : ∀ w ∈ U, f w * q.eval w - p.eval w = (nodalPolyComplex ζ₁).eval w * h w)
    (horth : ∀ j : Fin n,
      ∫ t in a..b, deriv γ t • ((γ t) ^ (j : ℕ) * h (γ t) / (nodalPolyComplex ζ₂).eval (γ t)) =
        0)
    (hK_off : ∀ z ∈ K, ∀ t ∈ uIcc a b, γ t ≠ z)
    (hK_wind : ∀ z ∈ K, TauCeti.Contour.windingNumber γ a b z = 1)
    {ε M_f δ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ)
    (hφ₁_le : ∀ z ∈ K, ∀ t ∈ uIcc a b,
      ‖((nodalPolyComplex ζ₁).eval z / q.eval z) /
        ((nodalPolyComplex ζ₁).eval (γ t) / q.eval (γ t))‖ ≤ ε)
    (hφ₂_le : ∀ z ∈ K, ∀ t ∈ uIcc a b,
      ‖((nodalPolyComplex ζ₂).eval z / q.eval z) /
        ((nodalPolyComplex ζ₂).eval (γ t) / q.eval (γ t))‖ ≤ ε)
    (hf_le : ∀ t ∈ uIcc a b, ‖f (γ t)‖ ≤ M_f)
    (hδ_le : ∀ z ∈ K, ∀ t ∈ uIcc a b, δ ≤ ‖γ t - z‖) :
    ratBestError K n f ≤
      (2 * Real.pi)⁻¹ * (M_f / δ) * (∫ t in a..b, ‖deriv γ t‖) * ε ^ 2 := by
  have hM_nn : 0 ≤ M_f := (norm_nonneg _).trans (hf_le a left_mem_uIcc)
  refine (ratBestError_le_of_rat p q hp hq hq0 hqK).trans (supNormOn_le (fun z hz ↦ ?_)
    (nonneg_contour_const hab (sq_nonneg ε) hM_nn hδ_pos))
  have heq := walsh_squared_contourIntegral_of_orthogonality hU hf hγ hγU hclosed hnull
    hζ₁_inj hζ₁U hwind_ζ₁ hoff_ζ₁ hζ₂_inj hζ₂U hwind_ζ₂ hoff_ζ₂ hdisj hp hq hh hfactor horth
    (hK_sub hz) (hK_off z hz) (hK_wind z hz) (hqK z hz)
  dsimp only at heq
  let φ : ℂ → ℂ := fun w ↦
    ((nodalPolyComplex ζ₁).eval w / q.eval w) * ((nodalPolyComplex ζ₂).eval w / q.eval w)
  have hφ_eq : ∀ w t : ℂ,
      (((nodalPolyComplex ζ₁).eval w / q.eval w) / ((nodalPolyComplex ζ₁).eval t / q.eval t)) *
        (((nodalPolyComplex ζ₂).eval w / q.eval w) / ((nodalPolyComplex ζ₂).eval t / q.eval t)) =
        φ w / φ t := fun w t ↦ div_mul_div_comm _ _ _ _
  have hφ_bound : ∀ w ∈ K, ∀ t ∈ uIcc a b, ‖φ w / φ (γ t)‖ ≤ ε ^ 2 := fun w hw t ht ↦ by
    rw [← hφ_eq w (γ t), norm_mul, sq]
    exact mul_le_mul (hφ₁_le w hw t ht) (hφ₂_le w hw t ht) (norm_nonneg _) hε
  rw [heq]
  have heq' :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          ((((nodalPolyComplex ζ₁).eval z / q.eval z) /
            ((nodalPolyComplex ζ₁).eval (γ t) / q.eval (γ t))) *
           (((nodalPolyComplex ζ₂).eval z / q.eval z) /
            ((nodalPolyComplex ζ₂).eval (γ t) / q.eval (γ t))) * (f (γ t) / (γ t - z))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t • ((φ z / φ (γ t)) * (f (γ t) / (γ t - z))) := by
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hφ_eq z (γ t)]
  rw [heq']
  exact norm_contour_kernel_integral_le hab hγ (sq_nonneg ε) hδ_pos hφ_bound hf_le hδ_le hz

/-! ### 5. Concrete Squaring and $\rho^2$ Padé Witnesses -/

/-- **Concrete `n = 1` squaring and contour-orthogonality witness** connecting
`Complex.stahl_two_n_plus_one_witness` (`f z = ((z - 2) ^ 2)⁻¹`, `p(z) = z + 4`,
`q(z) = -11 * z + 16 = -11 * (z - 16 / 11)`) to `walshPotential` and contour orthogonality:
splitting the `2n + 1 = 3` nodes into primary nodes `ζ₁ = ![0, 1]` and secondary node `ζ₂ = ![-1]`,
the remainder `h w = -(w + 1) / (w - 2) ^ 2` satisfies `1`-moment contour orthogonality on
`C(0, 3 / 2)`, upgrading the Cauchy–Hermite integral at `z = 1 / 2` (error `1 / 63 ≠ 0`) to the
squared-potential integral formula. -/
theorem walsh_two_n_plus_one_squaring_witness :
    let f : ℂ → ℂ := fun z ↦ ((z - 2) ^ 2)⁻¹
    let ζ₁ : Fin 2 → ℂ := ![0, 1]
    let ζ₂ : Fin 1 → ℂ := ![-1]
    let poles : Fin 1 → ℂ := ![16 / 11]
    let p : ℂ[X] := X + C 4
    let q : ℂ[X] := C (-11) * nodalPolyComplex poles
    let h : ℂ → ℂ := fun w ↦ -(w + 1) / (w - 2) ^ 2
    let γ : ℝ → ℂ := circleMap 0 (3 / 2)
    let z : ℂ := 1 / 2
    q = C (-11) * X + C 16 ∧
      (∀ w ∈ ball (0 : ℂ) (7 / 4),
        f w * q.eval w - p.eval w = (nodalPolyComplex ζ₁).eval w * h w) ∧
      (∀ j : Fin 1,
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          deriv γ t • ((γ t) ^ (j : ℕ) * h (γ t) / (nodalPolyComplex ζ₂).eval (γ t)) = 0) ∧
      f z - p.eval z / q.eval z = 1 / 63 ∧
      (1 / 63 : ℂ) ≠ 0 ∧
      f z - p.eval z / q.eval z =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), deriv γ t •
            ((walshPotential ζ₁ poles z / walshPotential ζ₁ poles (γ t)) * (f (γ t) / (γ t - z))) ∧
      let φ₂ : ℂ → ℂ := fun w ↦ (nodalPolyComplex ζ₂).eval w / q.eval w
      f z - p.eval z / q.eval z =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), deriv γ t •
            ((walshPotential ζ₁ poles z / walshPotential ζ₁ poles (γ t)) * (φ₂ z / φ₂ (γ t)) *
              (f (γ t) / (γ t - z))) := by
  intro f ζ₁ ζ₂ poles p q h γ z
  have hq_eq : q = C (-11) * X + C 16 := by
    dsimp only [q]
    rw [nodalPolyComplex_def, Fin.prod_univ_one]
    simp only [poles, Matrix.cons_val_zero, mul_sub, ← C_mul]
    norm_num
  have hsub : closedBall (0 : ℂ) (3 / 2) ⊆ ball (0 : ℂ) (7 / 4) :=
    closedBall_subset_ball (by norm_num)
  have hsub2_ne : ∀ w ∈ ball (0 : ℂ) (7 / 4), w - 2 ≠ 0 := by
    intro w hw h0
    have hnorm : ‖w‖ < 7 / 4 := by simpa using hw
    rw [sub_eq_zero.mp h0] at hnorm
    norm_num at hnorm
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) (7 / 4)) := fun w hw ↦
    (((differentiableAt_id.sub_const (2 : ℂ)).pow 2).inv
      (pow_ne_zero 2 (hsub2_ne w hw))).differentiableWithinAt
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) (7 / 4)) := fun w hw ↦
    ((differentiableAt_id.add_const (1 : ℂ)).neg.div
      ((differentiableAt_id.sub_const (2 : ℂ)).pow 2)
      (pow_ne_zero 2 (hsub2_ne w hw))).differentiableWithinAt
  have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 (2 * Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap 0 (3 / 2)).contDiffOn
  have hγU : ∀ t ∈ uIcc 0 (2 * Real.pi), γ t ∈ ball (0 : ℂ) (7 / 4) :=
    fun t _ ↦ hsub (circleMap_mem_closedBall 0 (by norm_num) t)
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    simpa [γ] using (periodic_circleMap (0 : ℂ) (3 / 2) 0).symm
  have hnull : TauCeti.Contour.IsNullHomologous γ 0 (2 * Real.pi) (ball (0 : ℂ) (7 / 4)) := by
    rw [TauCeti.Contour.isNullHomologous_iff]
    intro w hwU
    have hlt : (3 / 2 : ℝ) < dist w 0 := by
      have hn : ¬ dist w 0 < 7 / 4 := fun hlt ↦ hwU (mem_ball.mpr hlt)
      linarith
    exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist (by norm_num) hlt
  have hζ₁_inj : Function.Injective ζ₁ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ζ₁] at hij ⊢
  have hζ₁_ball : ∀ k : Fin 2, ζ₁ k ∈ ball (0 : ℂ) (3 / 2) := fun k ↦ by
    fin_cases k <;> simp [ζ₁]
    norm_num
  have hζ₁U : ∀ k : Fin 2, ζ₁ k ∈ ball (0 : ℂ) (7 / 4) := fun k ↦
    hsub (ball_subset_closedBall (hζ₁_ball k))
  have hwind_ζ₁ : ∀ k : Fin 2, TauCeti.Contour.windingNumber γ 0 (2 * Real.pi) (ζ₁ k) = 1 :=
    fun k ↦ TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp (hζ₁_ball k))
  have hoff_ζ₁ : ∀ k : Fin 2, ∀ t ∈ uIcc 0 (2 * Real.pi), γ t ≠ ζ₁ k :=
    fun k t _ ↦ circleMap_ne_mem_ball (hζ₁_ball k) t
  have hζ₂_inj : Function.Injective ζ₂ := fun i j _ ↦ Subsingleton.elim i j
  have hζ₂_ball : ∀ k : Fin 1, ζ₂ k ∈ ball (0 : ℂ) (3 / 2) := fun k ↦ by
    fin_cases k; simp [ζ₂]; norm_num
  have hζ₂U : ∀ k : Fin 1, ζ₂ k ∈ ball (0 : ℂ) (7 / 4) := fun k ↦
    hsub (ball_subset_closedBall (hζ₂_ball k))
  have hwind_ζ₂ : ∀ k : Fin 1, TauCeti.Contour.windingNumber γ 0 (2 * Real.pi) (ζ₂ k) = 1 :=
    fun k ↦ TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp (hζ₂_ball k))
  have hoff_ζ₂ : ∀ k : Fin 1, ∀ t ∈ uIcc 0 (2 * Real.pi), γ t ≠ ζ₂ k :=
    fun k t _ ↦ circleMap_ne_mem_ball (hζ₂_ball k) t
  have hdisj : ∀ i j, ζ₁ i ≠ ζ₂ j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ζ₁, ζ₂]; norm_num
  have hp_deg : p.natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hq_deg : q.natDegree ≤ 1 := by
    rw [hq_eq]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hfactor : ∀ w ∈ ball (0 : ℂ) (7 / 4),
      f w * q.eval w - p.eval w = (nodalPolyComplex ζ₁).eval w * h w := by
    intro w hw
    have hw2 : (w - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (hsub2_ne w hw)
    apply mul_right_cancel₀ hw2
    rw [hq_eq]
    dsimp only [f, p, h]
    simp only [nodalPolyComplex_eval, Fin.prod_univ_two, eval_add, eval_mul, eval_C, eval_X,
      ζ₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [sub_mul, mul_right_comm ((w - 2) ^ 2)⁻¹, inv_mul_cancel₀ hw2, one_mul,
      mul_assoc, div_mul_cancel₀ _ hw2]
    ring
  have horth : ∀ j : Fin 1,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        deriv γ t • ((γ t) ^ (j : ℕ) * h (γ t) / (nodalPolyComplex ζ₂).eval (γ t)) = 0 :=
    (contour_orthogonality_iff_eval_zero isOpen_ball hh_diff hγ_pw hγU hclosed hnull hζ₂_inj hζ₂U
      hoff_ζ₂ hwind_ζ₂).mpr fun k ↦ by fin_cases k; simp [h, ζ₂]
  have hinterp : ∀ k : Fin 2, f (ζ₁ k) * q.eval (ζ₁ k) = p.eval (ζ₁ k) := fun k ↦ by
    rw [← sub_eq_zero, hfactor (ζ₁ k) (hζ₁U k)]
    rw [(nodalPolyComplex_eval_eq_zero_iff ζ₁ (ζ₁ k)).mpr ⟨k, rfl⟩, zero_mul]
  have hz_ball : z ∈ ball (0 : ℂ) (3 / 2) := by simp only [mem_ball, dist_zero_right, z]; norm_num
  have hpoles_ball : poles 0 ∈ ball (0 : ℂ) (3 / 2) := by
    simp only [poles, Matrix.cons_val_zero, mem_ball, dist_zero_right]; norm_num
  have hpoles_z : ∀ j : Fin 1, z ≠ poles j := fun j ↦ by
    fin_cases j; simp [z, poles]; norm_num
  have hpoles_off : ∀ j : Fin 1, ∀ t ∈ uIcc 0 (2 * Real.pi), γ t ≠ poles j := fun j t _ ↦ by
    fin_cases j; exact circleMap_ne_mem_ball hpoles_ball t
  have hqz : q.eval z ≠ 0 := by
    rw [hq_eq]; simp only [z, eval_add, eval_mul, eval_C, eval_X]; norm_num
  have hc11 : (-11 : ℂ) ≠ 0 := by norm_num
  have hwalsh := walsh_hermite_contourIntegral_eq isOpen_ball hf_diff hγ_pw hγU hclosed hnull
    hζ₁_inj hζ₁U hwind_ζ₁ hoff_ζ₁ hp_deg poles hc11 rfl hinterp
    (hsub (ball_subset_closedBall hz_ball)) (fun t _ ↦ circleMap_ne_mem_ball hz_ball t)
    (TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp hz_ball))
    hpoles_z hpoles_off
  have hsq := walsh_squared_contourIntegral_of_orthogonality isOpen_ball hf_diff hγ_pw hγU
    hclosed hnull hζ₁_inj hζ₁U hwind_ζ₁ hoff_ζ₁ hζ₂_inj hζ₂U hwind_ζ₂ hoff_ζ₂ hdisj hp_deg
    hq_deg hh_diff hfactor horth (hsub (ball_subset_closedBall hz_ball))
    (fun t _ ↦ circleMap_ne_mem_ball hz_ball t)
    (TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp hz_ball)) hqz
  dsimp only at hsq
  have hsq' :
      f z - p.eval z / q.eval z =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), deriv γ t •
            ((walshPotential ζ₁ poles z / walshPotential ζ₁ poles (γ t)) *
              (((nodalPolyComplex ζ₂).eval z / q.eval z) /
                ((nodalPolyComplex ζ₂).eval (γ t) / q.eval (γ t))) * (f (γ t) / (γ t - z))) := by
    refine hsq.trans (congrArg _ (intervalIntegral.integral_congr fun t _ ↦ ?_))
    have hwt := walshPotential_div_eq_hermiteWeight_div ζ₁ poles hc11 rfl z (γ t)
    simp only [hermiteWeight_one_right] at hwt
    rw [← hwt]
  have hstahl := stahl_two_n_plus_one_witness
  dsimp only at hstahl
  exact ⟨hq_eq, hfactor, horth, by rw [hq_eq]; exact hstahl.1, hstahl.2.1, hwalsh, hsq'⟩

private lemma neg_cpow_half_re_pos_of_mem_slitPlane {z : ℂ} (hz : -z ∈ slitPlane) :
    0 < ((-z) ^ (1 / 2 : ℂ)).re := by
  have hpos := (sqrt_re_pos_iff (-z)).mpr hz
  change 0 < ((-z) ^ (2⁻¹ : ℂ)).re at hpos
  rwa [one_div]

private lemma continuousOn_one_sub_div_one_add_neg_cpow_half {K : Set ℂ}
    (hK_slit : K ⊆ {z : ℂ | -z ∈ slitPlane}) :
    ContinuousOn (fun z : ℂ ↦ (-z) ^ (1 / 2 : ℂ)) K ∧
      ContinuousOn (fun z : ℂ ↦
        (1 - (-z) ^ (1 / 2 : ℂ)) / (1 + (-z) ^ (1 / 2 : ℂ))) K := by
  have hs_cont : ContinuousOn (fun z : ℂ ↦ (-z) ^ (1 / 2 : ℂ)) K :=
    continuous_neg.continuousOn.cpow_const fun z hz ↦ hK_slit hz
  refine ⟨hs_cont, (continuousOn_const.sub hs_cont).div (continuousOn_const.add hs_cont)
    fun z hz h0 ↦ ?_⟩
  have hre : (1 + (-z) ^ (1 / 2 : ℂ)).re = 0 := by rw [h0, zero_re]
  rw [add_re, one_re] at hre
  linarith [neg_cpow_half_re_pos_of_mem_slitPlane (hK_slit hz)]

/-- **$\rho^2$ Padé square-root convergence witness**: on any compact subset `K` of
`{z : ℂ | -z ∈ slitPlane}`, the explicit type-`(n, n)` Heron/Padé rational approximants
`((sqrtPadeNum n).comp (-X)) / ((sqrtPadeDen n).comp (-X))` satisfy the squared geometric bound
`C₀ * (q ^ n) ^ 2` (with `q < 1`) both for their uniform sup-norm error on `K` and for the
minimax rational error `ratBestError K n (fun z ↦ (-z) ^ (1 / 2 : ℂ))`. -/
theorem pade_sqrt_rho_squared_witness {K : Set ℂ} (hK : IsCompact K)
    (hK_slit : K ⊆ {z : ℂ | -z ∈ slitPlane}) :
    let q : ℝ := supNormOn K (fun z ↦ (1 - (-z) ^ (1 / 2 : ℂ)) / (1 + (-z) ^ (1 / 2 : ℂ)))
    q < 1 ∧ ∃ C₀ > (0 : ℝ), ∀ n : ℕ,
      let P : ℂ[X] := (sqrtPadeNum n).comp (-X)
      let Q : ℂ[X] := (sqrtPadeDen n).comp (-X)
      P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧ (∀ z ∈ K, Q.eval z ≠ 0) ∧
        supNormOn K (fun z ↦ (-z) ^ (1 / 2 : ℂ) - P.eval z / Q.eval z) ≤ C₀ * (q ^ n) ^ 2 ∧
        ratBestError K n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ C₀ * (q ^ n) ^ 2 := by
  intro q
  have hq_lt : q < 1 := (ratBestError_neg_cpow_half_le hK hK_slit).1
  have hq_nn : 0 ≤ q := supNormOn_nonneg K _
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let s : ℂ → ℂ := fun z ↦ (-z) ^ (1 / 2 : ℂ)
  let φ : ℂ → ℂ := fun z ↦ (1 - s z) / (1 + s z)
  let M_s : ℝ := supNormOn K s
  let C₀ : ℝ := max (2 * M_s / (1 - q)) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs_re : ∀ z ∈ K, 0 < (s z).re := fun z hz ↦
    neg_cpow_half_re_pos_of_mem_slitPlane (hK_slit hz)
  have hs_sq : ∀ z, s z ^ 2 = -z := fun z ↦ by simp [s, one_div]
  obtain ⟨hs_cont, hφ_cont⟩ := continuousOn_one_sub_div_one_add_neg_cpow_half hK_slit
  refine ⟨hq_lt, C₀, hC₀_pos, fun n ↦ ?_⟩
  let P : ℂ[X] := (sqrtPadeNum n).comp (-X)
  let Q : ℂ[X] := (sqrtPadeDen n).comp (-X)
  have hnegX_deg : (-X : ℂ[X]).natDegree ≤ 1 := by rw [natDegree_neg, natDegree_X]
  have hP_deg : P.natDegree ≤ n :=
    natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ hnegX_deg).trans (by rw [mul_one]; exact natDegree_sqrtPadeNum_le n))
  have hQ_deg : Q.natDegree ≤ n :=
    natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ hnegX_deg).trans (by rw [mul_one]; exact natDegree_sqrtPadeDen_le n))
  have hQ0 : Q ≠ 0 := by
    intro h0
    have h00 : Q.eval 0 = 0 := by rw [h0, eval_zero]
    simp [Q, eval_comp] at h00
  have hQK : ∀ z ∈ K, Q.eval z ≠ 0 := fun z hz ↦ by
    simp only [Q, eval_comp, eval_neg, eval_X]
    rw [← hs_sq z]
    exact eval_sqrtPadeDen_sq_ne_zero_of_re_pos n (hs_re z hz)
  have hsup_le :
      supNormOn K (fun z ↦ (-z) ^ (1 / 2 : ℂ) - P.eval z / Q.eval z) ≤ C₀ * (q ^ n) ^ 2 := by
    refine supNormOn_le (fun z hz ↦ ?_) (mul_nonneg hC₀_pos.le (sq_nonneg _))
    have hdiff : (-z) ^ (1 / 2 : ℂ) - P.eval z / Q.eval z =
        2 * s z * φ z ^ (2 * n) / (1 + φ z ^ (2 * n)) := by
      change s z - P.eval z / Q.eval z = _
      simp only [P, Q, eval_comp, eval_neg, eval_X, ← hs_sq z]
      exact sub_sqrtPade_eq_of_re_pos n (hs_re z hz)
    have hφ_le : ‖φ z‖ ≤ q := norm_le_supNormOn hK hφ_cont hz
    have hpow_le : ‖φ z ^ (2 * n)‖ ≤ (q ^ n) ^ 2 := by
      rw [norm_pow, ← pow_mul, mul_comm n 2]
      exact pow_le_pow_left₀ (norm_nonneg _) hφ_le (2 * n)
    have hden_lb : 1 - q ≤ ‖1 + φ z ^ (2 * n)‖ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [mul_zero, pow_zero]
        have htwo : ‖(1 : ℂ) + 1‖ = 2 := by
          rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
          norm_num
        linarith
      · have hpow_q : ‖φ z ^ (2 * n)‖ ≤ q := by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) hφ_le (2 * n)).trans
            (pow_le_of_le_one hq_nn hq_lt.le (by omega))
        have htri : (1 : ℝ) ≤ ‖1 + φ z ^ (2 * n)‖ + ‖φ z ^ (2 * n)‖ := by
          calc
            (1 : ℝ) = ‖(1 + φ z ^ (2 * n)) - φ z ^ (2 * n)‖ := by
              rw [add_sub_cancel_right, norm_one]
            _ ≤ ‖1 + φ z ^ (2 * n)‖ + ‖φ z ^ (2 * n)‖ := norm_sub_le _ _
        linarith
    have hs_le : ‖s z‖ ≤ M_s := norm_le_supNormOn hK hs_cont hz
    have hnum_le : ‖2 * s z * φ z ^ (2 * n)‖ ≤ 2 * M_s * (q ^ n) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      calc
        2 * ‖s z‖ * ‖φ z ^ (2 * n)‖ ≤ 2 * M_s * ‖φ z ^ (2 * n)‖ := by gcongr
        _ ≤ 2 * M_s * (q ^ n) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by norm_num) (supNormOn_nonneg K s))
    have hnum_nn : 0 ≤ 2 * M_s * (q ^ n) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (supNormOn_nonneg K s)) (sq_nonneg _)
    rw [hdiff, norm_div]
    calc
      ‖2 * s z * φ z ^ (2 * n)‖ / ‖1 + φ z ^ (2 * n)‖
          ≤ (2 * M_s * (q ^ n) ^ 2) / (1 - q) := div_le_div₀ hnum_nn hnum_le h1q_pos hden_lb
      _ = (2 * M_s / (1 - q)) * (q ^ n) ^ 2 := by ring
      _ ≤ C₀ * (q ^ n) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  exact ⟨hP_deg, hQ_deg, hQ0, hQK, hsup_le,
    (ratBestError_le_of_rat P Q hP_deg hQ_deg hQ0 hQK).trans hsup_le⟩

/-- **Concrete disk $\rho^2$ Padé witness**: on `K = closedBall (-1 : ℂ) (1 / 2)`, the
contraction modulus `q` satisfies `0 < q ∧ q < 1` (so `(q ^ n) ^ 2` is strictly smaller than `q ^ n`
for `n ≥ 1`), and the Heron/Padé approximants `sqrtPadeNum n / sqrtPadeDen n` satisfy
`ratBestError (closedBall (-1 : ℂ) (1 / 2)) n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ C₀ * (q ^ n) ^ 2`.
-/
theorem pade_sqrt_rho_squared_closedBall_witness :
    let K : Set ℂ := closedBall (-1 : ℂ) (1 / 2)
    let q : ℝ := supNormOn K (fun z ↦ (1 - (-z) ^ (1 / 2 : ℂ)) / (1 + (-z) ^ (1 / 2 : ℂ)))
    0 < q ∧ q < 1 ∧ ∃ C₀ > (0 : ℝ), ∀ n : ℕ,
      ratBestError K n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ C₀ * (q ^ n) ^ 2 := by
  intro K q
  have hK_slit : K ⊆ {z : ℂ | -z ∈ slitPlane} := fun z hz ↦ by
    have hnorm : ‖(-z) - 1‖ ≤ 1 / 2 := by
      have h : ‖z - (-1 : ℂ)‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hz
      rwa [show (-z) - 1 = -(z - (-1 : ℂ)) by ring, norm_neg]
    have hre_sub : -((-z) - 1).re ≤ 1 / 2 :=
      (neg_le_abs _).trans ((abs_re_le_norm _).trans hnorm)
    have hre_pos : 0 < (-z).re := by simp only [sub_re, one_re] at hre_sub; linarith
    exact mem_slitPlane_iff.mpr (Or.inl hre_pos)
  obtain ⟨hq_lt, C₀, hC₀_pos, hbound⟩ :=
    pade_sqrt_rho_squared_witness (isCompact_closedBall (-1 : ℂ) (1 / 2)) hK_slit
  have hhalf_mem : (-1 / 2 : ℂ) ∈ K := by
    rw [mem_closedBall_iff_norm, show (-1 / 2 : ℂ) - (-1 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hhalf_ne :
      (1 - (-(-1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) / (1 + (-(-1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
    have hsq2 : (-(-1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [show -(-1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, ofReal_inv]
    rw [hsq2]
    have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hinv_lt1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt1
    have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    refine div_ne_zero (fun h0 ↦ ?_) (fun h0 ↦ ?_)
    · have hr := ofReal_eq_zero.mp (by push_cast; exact h0 : ((1 - (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 0)
      linarith
    · have hr := ofReal_eq_zero.mp (by push_cast; exact h0 : ((1 + (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 0)
      linarith
  have hφ_cont := (continuousOn_one_sub_div_one_add_neg_cpow_half hK_slit).2
  have hq_pos : 0 < q := (norm_pos_iff.mpr hhalf_ne).trans_le
    (norm_le_supNormOn (isCompact_closedBall (-1 : ℂ) (1 / 2)) hφ_cont hhalf_mem)
  exact ⟨hq_pos, hq_lt, C₀, hC₀_pos, fun n ↦ (hbound n).2.2.2.2.2⟩

end OrthogonalityAndSquaring

end Papers.arxiv_2501_00902

end
