module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05081.CPNProjector

/-!
# $\mathfrak{su}(N)$ Projector Currents, Lax Pair, and Chiral Condition for $\mathbb{CP}^{N-1}$

This module formalizes the $\mathfrak{su}(N)$ projector currents, projector EOM, and Lax
connection of Section 2.1 of Ferko, Galli, Huang, and
Tartaglino-Mazzucchelli (`arXiv:2509.05081v1`):

1. Real $\mathfrak{su}(N)$-valued current $K_\mu = \comm{\partial_\mu P}{P}$ (`projCurrent`),
   action identity $K_\mu\phi = D_\mu\phi$, skew-adjointness and tracelessness ($K_\mu \in
   \mathfrak{su}(N)$), Lagrangian $\mathcal{L} = -\frac{1}{2}\mathrm{tr}(K_\mu K^\mu)$, and
   topological charge density
   $\rho = \frac{i}{4\pi}\epsilon^{\mu\nu}\mathrm{tr}(P\comm{K_\mu}{K_\nu})$.
2. Complexified currents $K_\pm$ (`projCurrentPlus`, `projCurrentMinus`), complexified Lagrangian
   $\mathcal{L} = -2\mathrm{tr}(K_+ K_-)$, charge density $\rho = \frac{1}{\pi}\mathrm{tr}(P
   \comm{K_+}{K_-})$, stress tensor $T_{\pm\pm} = -\mathrm{tr}(K_\pm^2)$, and equivalences of
   the projector EOM $\comm{\partial^2 P}{P} = 0$ and $\partial_+ K_- + \partial_- K_+ = 0$ with
   `cpnEOM`.
3. Off-shell commutator identity $\comm{K_+}{K_-} = \frac{1}{2}(\partial_+ K_- - \partial_- K_+)$,
   the Lax connection $L_\pm = \frac{2}{1 \pm z} K_\pm$ (`cpnLaxPlus`, `cpnLaxMinus`) with
   zero-curvature equivalence to `cpnEOM`, and the chiral projector condition
   $P\partial_\pm P = 0 \iff D_\mp \phi = 0$.

## Source correspondence

Corresponds to Section 2.1 (lines 1010–1071) of
`current_draft.tex`.
-/

public section

open Matrix Set Complex
open scoped Topology

namespace Papers.arxiv_2509_05081

noncomputable section

variable {N : ℕ}

section CurrentsAndLaxPair

/-- Current $K_\mu = \comm{\partial_\mu P}{P}$ (Eq. (2.45)). -/
def projCurrent (μ : Fin 2) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    Matrix (Fin N) (Fin N) ℂ :=
  ⁅matCoordDeriv μ (projMatrix φ) x, projMatrix φ x⁆

theorem projCurrent_def (μ : Fin 2) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    projCurrent μ φ x = ⁅matCoordDeriv μ (projMatrix φ) x, projMatrix φ x⁆ := by rfl

/-- On unit multiplets, $K_\mu = (D_\mu \phi)\phi^\dagger - \phi(D_\mu \phi)^\dagger$. -/
theorem projCurrent_eq_rankOneMat {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    projCurrent μ φ x =
      rankOneMat (covDeriv μ φ x) (φ x) - rankOneMat (φ x) (covDeriv μ φ x) := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  rw [projCurrent_def, Ring.lie_def, matCoordDeriv_projMatrix_eq hφ hunit μ,
    projMatrix_def, add_mul, mul_add, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, inner_multiplet_self, hx,
    Complex.ofReal_one, one_smul, inner_multiplet_covDeriv hx μ, inner_covDeriv_multiplet hx μ]
  simp

/-- Action identity $K_\mu \phi = D_\mu \phi$ (Eq. (2.46)). -/
theorem projCurrent_applyMat {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    applyMat (projCurrent μ φ x) (φ x) = covDeriv μ φ x := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  rw [projCurrent_eq_rankOneMat hφ hunit μ, applyMat_sub, applyMat_rankOneMat,
    applyMat_rankOneMat, inner_multiplet_self, hx, Complex.ofReal_one, one_smul,
    inner_covDeriv_multiplet hx μ, zero_smul, sub_zero]

@[simp]
theorem trace_projCurrent (μ : Fin 2) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    (projCurrent μ φ x).trace = 0 := by
  rw [projCurrent_def, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem projCurrent_conjTranspose {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    (projCurrent μ φ x)ᴴ = -projCurrent μ φ x := by
  rw [projCurrent_eq_rankOneMat hφ hunit μ, Matrix.conjTranspose_sub,
    rankOneMat_conjTranspose, rankOneMat_conjTranspose]
  abel

/-- $K_\mu \in \mathfrak{su}(N)$: `projCurrent μ φ x` is traceless and skew-adjoint
(Eq. (2.50)). -/
theorem projCurrent_mem_skewAdjoint {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    projCurrent μ φ x ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℂ) := by
  change star (projCurrent μ φ x) = -projCurrent μ φ x
  rw [Matrix.star_eq_conjTranspose]
  exact projCurrent_conjTranspose hφ hunit μ

/-- Lagrangian via currents: $\mathcal{L} = -\frac{1}{2}\mathrm{tr}(K_\mu K^\mu)$
(Eq. (2.47)). -/
theorem cpnLagrangian_eq_neg_half_trace_projCurrent {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (cpnLagrangian φ x : ℂ) =
      -(1 / 2 : ℂ) * ∑ μ : Fin 2, (projCurrent μ φ x * projCurrent μ φ x).trace := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  rw [cpnLagrangian_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [projCurrent_eq_rankOneMat hφ hunit μ, sub_mul, mul_sub, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    inner_multiplet_covDeriv hx μ, inner_covDeriv_multiplet hx μ,
    inner_multiplet_self, hx, Complex.ofReal_one]
  simp only [zero_smul, one_smul, Matrix.trace_zero, Matrix.trace_smul, trace_rankOneMat,
    inner_multiplet_self, hx, Complex.ofReal_one, smul_eq_mul]
  push_cast
  ring

/-- Topological charge density
$\rho = \frac{i}{4\pi}\epsilon^{\mu\nu}\mathrm{tr}(P\comm{K_\mu}{K_\nu})$ (Eq. (2.48)). -/
theorem topoChargeDensity_eq_trace_projCurrent {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ((topoChargeDensity φ x : ℝ) : ℂ) =
      (Complex.I / (4 * (Real.pi : ℂ))) * ∑ μ : Fin 2, ∑ ν : Fin 2,
        (eps2 μ ν : ℂ) * (projMatrix φ x * ⁅projCurrent μ φ x, projCurrent ν φ x⁆).trace := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hterm : ∀ μ ν : Fin 2,
      (projMatrix φ x * ⁅projCurrent μ φ x, projCurrent ν φ x⁆).trace =
        inner ℂ (covDeriv ν φ x) (covDeriv μ φ x) -
          inner ℂ (covDeriv μ φ x) (covDeriv ν φ x) := by
    intro μ ν
    have hmul : ∀ α β : Fin 2,
        projMatrix φ x * (projCurrent α φ x * projCurrent β φ x) =
          (-inner ℂ (covDeriv α φ x) (covDeriv β φ x)) • projMatrix φ x := by
      intro α β
      have hAB : projCurrent α φ x * projCurrent β φ x =
          -rankOneMat (covDeriv α φ x) (covDeriv β φ x) -
            inner ℂ (covDeriv α φ x) (covDeriv β φ x) • projMatrix φ x := by
        rw [projCurrent_eq_rankOneMat hφx hunit α, projCurrent_eq_rankOneMat hφx hunit β,
          sub_mul, mul_sub, mul_sub, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
          rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
          inner_multiplet_covDeriv hx β, inner_covDeriv_multiplet hx α,
          inner_multiplet_self, hx, Complex.ofReal_one, projMatrix_def]
        simp only [zero_smul, one_smul, sub_zero, zero_sub]
      rw [hAB, projMatrix_def, mul_sub, mul_neg, mul_smul_comm, rankOneMat_mul_rankOneMat,
        rankOneMat_mul_rankOneMat, inner_multiplet_covDeriv hx α, inner_multiplet_self, hx,
        Complex.ofReal_one, zero_smul, one_smul, neg_zero, zero_sub, neg_smul]
    rw [Ring.lie_def, mul_sub, Matrix.trace_sub, hmul μ ν, hmul ν μ,
      Matrix.trace_smul, Matrix.trace_smul, trace_projMatrix hx]
    simp [smul_eq_mul]
    ring
  rw [topoChargeDensity_eq_covDeriv hφ hunit]
  simp only [Fin.sum_univ_two, eps2_zero_zero, eps2_zero_one, eps2_one_zero, eps2_one_one,
    zero_mul, one_mul, neg_one_mul, zero_add, add_zero, hterm]
  set z := inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)
  have h10 : inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) = starRingEnd ℂ z :=
    (inner_conj_symm _ _).symm
  have hsub : starRingEnd ℂ z - z = -2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  have him : (Complex.I * z).re = -z.im := by simp [Complex.mul_re]
  have him' : (Complex.I * starRingEnd ℂ z).re = z.im := by simp [Complex.mul_re]
  rw [h10, him, him']
  have hsub' : z - starRingEnd ℂ z = 2 * Complex.I * (z.im : ℂ) := by
    rw [← neg_sub (starRingEnd ℂ z) z, hsub]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [hsub, hsub']
  field_simp [hpi]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Complexified current $K_+ = \frac{1}{2}(K_0 - i K_1)$. -/
def projCurrentPlus (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (projCurrent 0 φ x - Complex.I • projCurrent 1 φ x)

/-- Complexified current $K_- = \frac{1}{2}(K_0 + i K_1)$. -/
def projCurrentMinus (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (projCurrent 0 φ x + Complex.I • projCurrent 1 φ x)

theorem projCurrentPlus_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    projCurrentPlus φ x =
      (1 / 2 : ℂ) • (projCurrent 0 φ x - Complex.I • projCurrent 1 φ x) := by rfl

theorem projCurrentMinus_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    projCurrentMinus φ x =
      (1 / 2 : ℂ) • (projCurrent 0 φ x + Complex.I • projCurrent 1 φ x) := by rfl

theorem projCurrentPlus_eq_commutator (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    projCurrentPlus φ x = ⁅matCoordDerivPlus (projMatrix φ) x, projMatrix φ x⁆ := by
  rw [projCurrentPlus_def, projCurrent_def, projCurrent_def, matCoordDerivPlus_def,
    Ring.lie_def, Ring.lie_def, Ring.lie_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
  ring

theorem projCurrentMinus_eq_commutator (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    projCurrentMinus φ x = ⁅matCoordDerivMinus (projMatrix φ) x, projMatrix φ x⁆ := by
  rw [projCurrentMinus_def, projCurrent_def, projCurrent_def, matCoordDerivMinus_def,
    Ring.lie_def, Ring.lie_def, Ring.lie_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
  ring

theorem projCurrentPlus_eq_rankOneMat {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    projCurrentPlus φ x =
      rankOneMat (covDerivPlus φ x) (φ x) - rankOneMat (φ x) (covDerivMinus φ x) := by
  rw [projCurrentPlus_def, projCurrent_eq_rankOneMat hφ hunit 0,
    projCurrent_eq_rankOneMat hφ hunit 1, covDerivPlus_def, covDerivMinus_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, rankOneMat_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_mul,
    map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

theorem projCurrentMinus_eq_rankOneMat {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    projCurrentMinus φ x =
      rankOneMat (covDerivMinus φ x) (φ x) - rankOneMat (φ x) (covDerivPlus φ x) := by
  rw [projCurrentMinus_def, projCurrent_eq_rankOneMat hφ hunit 0,
    projCurrent_eq_rankOneMat hφ hunit 1, covDerivMinus_def, covDerivPlus_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, rankOneMat_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_mul,
    map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- Complexified Lagrangian $\mathcal{L} = -2\mathrm{tr}(K_+ K_-)$ (Eq. (2.51)). -/
theorem cpnLagrangian_eq_neg_two_trace_projCurrentPM {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (cpnLagrangian φ x : ℂ) = -2 * (projCurrentPlus φ x * projCurrentMinus φ x).trace := by
  rw [cpnLagrangian_eq_neg_half_trace_projCurrent hφ hunit, Fin.sum_univ_two, projCurrentPlus_def,
    projCurrentMinus_def]
  have h01 : (projCurrent 0 φ x * projCurrent 1 φ x).trace =
      (projCurrent 1 φ x * projCurrent 0 φ x).trace := Matrix.trace_mul_comm _ _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_add, smul_eq_mul, h01]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Complexified topological charge density $\rho = \frac{1}{\pi}\mathrm{tr}(P\comm{K_+}{K_-})$
(Eq. (2.52)). -/
theorem topoChargeDensity_eq_projCurrentPM {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ((topoChargeDensity φ x : ℝ) : ℂ) = (1 / (Real.pi : ℂ)) *
      (projMatrix φ x * ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆).trace := by
  have heq : ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ =
      (Complex.I / 2 : ℂ) • ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ := by
    rw [projCurrentPlus_def, projCurrentMinus_def, Ring.lie_def, Ring.lie_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h10 : ⁅projCurrent 1 φ x, projCurrent 0 φ x⁆ = -⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ :=
    by rw [Ring.lie_def, Ring.lie_def]; abel
  rw [topoChargeDensity_eq_trace_projCurrent hφ hunit]
  simp_rw [Fin.sum_univ_two]
  simp only [eps2_zero_zero, eps2_zero_one, eps2_one_zero, eps2_one_one, Complex.ofReal_zero,
    zero_mul, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, zero_add, add_zero, h10,
    mul_neg, Matrix.trace_neg]
  rw [heq, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Complexified stress tensor $T_{++} = -\mathrm{tr}(K_+^2)$ (Eq. (2.54)). -/
theorem cpnStressTensorPP_eq_neg_trace {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnStressTensorPP φ x = -(projCurrentPlus φ x * projCurrentPlus φ x).trace := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hp_orth : inner ℂ (φ x) (covDerivPlus φ x) = 0 := by
    rw [covDerivPlus_def, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have hm_orth : inner ℂ (covDerivMinus φ x) (φ x) = 0 := by
    rw [covDerivMinus_def, inner_smul_left, inner_add_left, inner_smul_left,
      inner_covDeriv_multiplet hx 0, inner_covDeriv_multiplet hx 1]
    simp
  rw [cpnStressTensorPP_eq_inner, projCurrentPlus_eq_rankOneMat hφ hunit, sub_mul, mul_sub,
    mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    hp_orth, hm_orth, inner_multiplet_self, hx, Complex.ofReal_one]
  simp only [zero_smul, one_smul, Matrix.trace_zero, Matrix.trace_smul, trace_rankOneMat,
    inner_multiplet_self, hx, Complex.ofReal_one, smul_eq_mul]
  ring

/-- Complexified stress tensor $T_{--} = -\mathrm{tr}(K_-^2)$ (Eq. (2.54)). -/
theorem cpnStressTensorMM_eq_neg_trace {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnStressTensorMM φ x = -(projCurrentMinus φ x * projCurrentMinus φ x).trace := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hm_orth : inner ℂ (φ x) (covDerivMinus φ x) = 0 := by
    rw [covDerivMinus_def, inner_smul_right, inner_add_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have hp_orth : inner ℂ (covDerivPlus φ x) (φ x) = 0 := by
    rw [covDerivPlus_def, inner_smul_left, inner_sub_left, inner_smul_left,
      inner_covDeriv_multiplet hx 0, inner_covDeriv_multiplet hx 1]
    simp
  rw [cpnStressTensorMM_eq_inner, projCurrentMinus_eq_rankOneMat hφ hunit, sub_mul, mul_sub,
    mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
    hm_orth, hp_orth, inner_multiplet_self, hx, Complex.ofReal_one]
  simp only [zero_smul, one_smul, Matrix.trace_zero, Matrix.trace_smul, trace_rankOneMat,
    inner_multiplet_self, hx, Complex.ofReal_one, smul_eq_mul]
  ring

/-- Projector equation of motion $\comm{\partial^\mu \partial_\mu P}{P} = 0$ (Eq. (2.44)). -/
def projEOM (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Prop :=
  ⁅∑ μ : Fin 2, matCoordDeriv μ (matCoordDeriv μ (projMatrix φ)) x, projMatrix φ x⁆ = 0

theorem projEOM_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    projEOM φ x ↔
      ⁅∑ μ : Fin 2, matCoordDeriv μ (matCoordDeriv μ (projMatrix φ)) x, projMatrix φ x⁆ = 0 :=
  Iff.rfl

private lemma matCoordDeriv_projCurrent_eq {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    matCoordDeriv μ (projCurrent μ φ) x =
      rankOneMat (covDerivAlong φ μ (covDeriv μ φ) x) (φ x) -
        rankOneMat (φ x) (covDerivAlong φ μ (covDeriv μ φ) x) := by
  have hφ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 x, projCurrent μ φ y =
      rankOneMat (covDeriv μ φ y) (φ y) - rankOneMat (φ y) (covDeriv μ φ y) :=
    (hφ_ev.and (eventually_nhds_iff.mpr (by
      obtain ⟨s, hs_sub, hs_open, hx_s⟩ := eventually_nhds_iff.mp hunit
      exact ⟨s, fun y hy ↦ eventually_nhds_iff.mpr ⟨s, hs_sub, hs_open, hy⟩, hs_open, hx_s⟩))).mono
      fun y ⟨hφy, huy⟩ ↦ projCurrent_eq_rankOneMat hφy huy μ
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hd_diff : DifferentiableAt ℝ (covDeriv μ φ) x := by
    have hfn : covDeriv μ φ = fun y ↦ coordDeriv μ φ y - inner ℂ (φ y) (coordDeriv μ φ y) • φ y :=
      funext fun y ↦ covDeriv_def μ φ y
    rw [hfn]
    exact (differentiableAt_coordDeriv hφ μ).sub
      (((differentiableAt_multiplet_inner hφx
        (differentiableAt_coordDeriv hφ μ)).hasFDerivAt.smul hφx.hasFDerivAt).differentiableAt)
  have hmat_ev : ∀ i j : Fin N, (fun y ↦ projCurrent μ φ y i j) =ᶠ[𝓝 x]
      fun y ↦ (rankOneMat (covDeriv μ φ y) (φ y) - rankOneMat (φ y) (covDeriv μ φ y)) i j :=
    fun i j ↦ hev.mono fun y hy ↦ congrFun (congrFun hy i) j
  have hcd_eq : matCoordDeriv μ (projCurrent μ φ) x =
      matCoordDeriv μ (fun y ↦ rankOneMat (covDeriv μ φ y) (φ y) -
        rankOneMat (φ y) (covDeriv μ φ y)) x := by
    ext i j
    rw [matCoordDeriv_apply, matCoordDeriv_apply, coordDeriv_def,
      Filter.EventuallyEq.fderiv_eq (hmat_ev i j), ← coordDeriv_def]
  rw [hcd_eq, matCoordDeriv_sub (matDifferentiableAt_rankOneMat hd_diff hφx)
    (matDifferentiableAt_rankOneMat hφx hd_diff) μ,
    matCoordDeriv_rankOneMat hd_diff hφx μ, matCoordDeriv_rankOneMat hφx hd_diff μ]
  have hcd_cov : coordDeriv μ (covDeriv μ φ) x =
      covDerivAlong φ μ (covDeriv μ φ) x +
        inner ℂ (φ x) (coordDeriv μ φ x) • covDeriv μ φ x := by
    rw [covDerivAlong_def]; abel
  have hcd_φ : coordDeriv μ φ x = covDeriv μ φ x + inner ℂ (φ x) (coordDeriv μ φ x) • φ x := by
    rw [covDeriv_def]; abel
  have hconj_c : starRingEnd ℂ (inner ℂ (φ x) (coordDeriv μ φ x)) =
      -inner ℂ (φ x) (coordDeriv μ φ x) := by
    rw [inner_conj_symm]; exact inner_coordDeriv_multiplet_eq_neg hφx hunit μ
  rw [hcd_φ, hcd_cov]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, rankOneMat_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, map_add, map_mul, hconj_c]
  ring

private lemma matCoordDeriv_projCurrent_eq_commutator {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) (μ : Fin 2) :
    matCoordDeriv μ (projCurrent μ φ) x =
      ⁅matCoordDeriv μ (matCoordDeriv μ (projMatrix φ)) x, projMatrix φ x⁆ := by
  have hP_cd : MatContDiffAt (projMatrix φ) x := matContDiffAt_projMatrix hφ
  have hP_diff : MatDifferentiableAt (projMatrix φ) x :=
    matDifferentiableAt_of_matContDiffAt hP_cd
  have hdP_diff : MatDifferentiableAt (matCoordDeriv μ (projMatrix φ)) x :=
    matDifferentiableAt_matCoordDeriv hP_cd μ
  have hfn : projCurrent μ φ =
      fun y ↦ ⁅matCoordDeriv μ (projMatrix φ) y, projMatrix φ y⁆ :=
    funext fun y ↦ projCurrent_def μ φ y
  rw [hfn, matCoordDeriv_commutator hdP_diff hP_diff μ]
  simp only [Ring.lie_def, sub_self, add_zero]

/-- Equivalence between the projector EOM $\comm{\partial^2 P}{P} = 0$ (Eq. (2.44)) and `cpnEOM`.
-/
theorem projEOM_iff_cpnEOM {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    projEOM φ x ↔ cpnEOM φ x := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  let W := ∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x + (cpnLagrangian φ x : ℂ) • φ x
  have hW_perp : inner ℂ (φ x) W = 0 := by
    simp only [W, inner_add_right, inner_smul_right, inner_multiplet_self, hx, Complex.ofReal_one,
      mul_one, inner_multiplet_covDerivSq hφ hunit, neg_add_cancel]
  have hadd_lie : ∀ A B C : Matrix (Fin N) (Fin N) ℂ, ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
    intro A B C; rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, add_mul, mul_add]; abel
  have hW_comm : ⁅∑ μ : Fin 2, matCoordDeriv μ (matCoordDeriv μ (projMatrix φ)) x,
      projMatrix φ x⁆ =
      rankOneMat W (φ x) - rankOneMat (φ x) W := by
    rw [Fin.sum_univ_two, hadd_lie,
      ← matCoordDeriv_projCurrent_eq_commutator hφ 0,
      ← matCoordDeriv_projCurrent_eq_commutator hφ 1,
      matCoordDeriv_projCurrent_eq hφ hunit 0, matCoordDeriv_projCurrent_eq hφ hunit 1]
    simp only [W, Fin.sum_univ_two, rankOneMat_add_left, rankOneMat_add_right]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, rankOneMat_apply, PiLp.smul_apply,
      smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  rw [projEOM_def, cpnEOM_def, hW_comm]
  change rankOneMat W (φ x) - rankOneMat (φ x) W = 0 ↔ W = 0
  constructor
  · intro h
    have hm := congrArg (applyMat · (φ x)) h
    rw [applyMat_sub, applyMat_rankOneMat, applyMat_rankOneMat, applyMat_zero,
      inner_multiplet_self, hx, Complex.ofReal_one, one_smul,
      show inner ℂ W (φ x) = 0 by rw [← inner_conj_symm, hW_perp, map_zero],
      zero_smul, sub_zero] at hm
    exact hm
  · intro h
    rw [h, rankOneMat_zero_left, rankOneMat_zero_right, sub_self]

/-- Complexified current divergence EOM:
$\partial_+ K_- + \partial_- K_+ = 0 \iff \text{cpnEOM}$ (Eq. (2.53)). -/
theorem projCurrentPM_div_iff_cpnEOM {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    matCoordDerivPlus (projCurrentMinus φ) x + matCoordDerivMinus (projCurrentPlus φ) x = 0 ↔
      cpnEOM φ x := by
  have hP_cd : MatContDiffAt (projMatrix φ) x := matContDiffAt_projMatrix hφ
  have hK_diff : ∀ μ : Fin 2, MatDifferentiableAt (projCurrent μ φ) x := fun μ ↦ by
    have hfn : projCurrent μ φ = fun y ↦ ⁅matCoordDeriv μ (projMatrix φ) y, projMatrix φ y⁆ :=
      funext fun y ↦ projCurrent_def μ φ y
    rw [hfn]
    exact matDifferentiableAt_commutator (matDifferentiableAt_matCoordDeriv hP_cd μ)
      (matDifferentiableAt_of_matContDiffAt hP_cd)
  have hkm : projCurrentMinus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentMinus_def φ y
  have hdiv : matCoordDerivPlus (projCurrentMinus φ) x +
      matCoordDerivMinus (projCurrentPlus φ) x =
      (1 / 2 : ℂ) • (matCoordDeriv 0 (projCurrent 0 φ) x +
        matCoordDeriv 1 (projCurrent 1 φ) x) := by
    have hk1m : MatDifferentiableAt (fun y ↦ Complex.I • projCurrent 1 φ y) x :=
      matDifferentiableAt_const_smul Complex.I (hK_diff 1)
    have hk1neg : MatDifferentiableAt (fun y ↦ (-Complex.I) • projCurrent 1 φ y) x :=
      matDifferentiableAt_const_smul (-Complex.I) (hK_diff 1)
    have hsm : MatDifferentiableAt (fun y ↦ projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) x :=
      matDifferentiableAt_add (hK_diff 0) hk1m
    have hsp : MatDifferentiableAt
        (fun y ↦ projCurrent 0 φ y + (-Complex.I) • projCurrent 1 φ y) x :=
      matDifferentiableAt_add (hK_diff 0) hk1neg
    have hkm' : projCurrentMinus φ =
        fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) := hkm
    have hkp' : projCurrentPlus φ =
        fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + (-Complex.I) • projCurrent 1 φ y) := by
      funext y; rw [projCurrentPlus_def, neg_smul, sub_eq_add_neg]
    have hstep : ∀ (a : ℂ) (_ : MatDifferentiableAt (fun y ↦ a • projCurrent 1 φ y) x)
        (hs : MatDifferentiableAt (fun y ↦ projCurrent 0 φ y + a • projCurrent 1 φ y) x)
        (μ : Fin 2),
        matCoordDeriv μ (fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + a • projCurrent 1 φ y)) x =
          (1 / 2 : ℂ) • (matCoordDeriv μ (projCurrent 0 φ) x +
            a • matCoordDeriv μ (projCurrent 1 φ) x) := by
      intro a ha hs μ
      rw [matCoordDeriv_const_smul _ hs μ, matCoordDeriv_add (hK_diff 0) ha μ,
        matCoordDeriv_const_smul a (hK_diff 1) μ]
    rw [matCoordDerivPlus_def, matCoordDerivMinus_def, hkm', hkp',
      hstep Complex.I hk1m hsm 0, hstep Complex.I hk1m hsm 1,
      hstep (-Complex.I) hk1neg hsp 0, hstep (-Complex.I) hk1neg hsp 1]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hadd_lie : ∀ A B C : Matrix (Fin N) (Fin N) ℂ, ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
    intro A B C; rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, add_mul, mul_add]; abel
  rw [hdiv, ← projEOM_iff_cpnEOM hφ hunit, projEOM_def, Fin.sum_univ_two, hadd_lie,
    ← matCoordDeriv_projCurrent_eq_commutator hφ 0,
    ← matCoordDeriv_projCurrent_eq_commutator hφ 1]
  constructor
  · intro h
    have h2 := congrArg ((2 : ℂ) • ·) h
    simpa [smul_smul] using h2
  · intro h
    rw [h, smul_zero]

/-- Off-shell commutator identity $\comm{K_+}{K_-} = \frac{1}{2}(\partial_+ K_- - \partial_- K_+)$
(Eq. (2.56)). -/
theorem projCurrent_commutator_eq_half_curl {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ =
      (1 / 2 : ℂ) • (matCoordDerivPlus (projCurrentMinus φ) x -
        matCoordDerivMinus (projCurrentPlus φ) x) := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hP_cd : MatContDiffAt (projMatrix φ) x := matContDiffAt_projMatrix hφ
  have hP_diff : MatDifferentiableAt (projMatrix φ) x :=
    matDifferentiableAt_of_matContDiffAt hP_cd
  have hdP_diff : ∀ μ : Fin 2, MatDifferentiableAt (matCoordDeriv μ (projMatrix φ)) x :=
    fun μ ↦ matDifferentiableAt_matCoordDeriv hP_cd μ
  have hdPm_diff : MatDifferentiableAt (matCoordDerivMinus (projMatrix φ)) x := by
    have hfn : matCoordDerivMinus (projMatrix φ) = fun y ↦ (1 / 2 : ℂ) •
        (matCoordDeriv 0 (projMatrix φ) y + Complex.I • matCoordDeriv 1 (projMatrix φ) y) :=
      funext fun y ↦ matCoordDerivMinus_def (projMatrix φ) y
    rw [hfn]
    exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
      (matDifferentiableAt_add (hdP_diff 0) (matDifferentiableAt_const_smul Complex.I (hdP_diff 1)))
  have hdPp_diff : MatDifferentiableAt (matCoordDerivPlus (projMatrix φ)) x := by
    have hfn : matCoordDerivPlus (projMatrix φ) = fun y ↦ (1 / 2 : ℂ) •
        (matCoordDeriv 0 (projMatrix φ) y - Complex.I • matCoordDeriv 1 (projMatrix φ) y) :=
      funext fun y ↦ matCoordDerivPlus_def (projMatrix φ) y
    rw [hfn]
    exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
      (matDifferentiableAt_sub (hdP_diff 0) (matDifferentiableAt_const_smul Complex.I (hdP_diff 1)))
  have hkm_eq : matCoordDerivPlus (projCurrentMinus φ) x =
      ⁅matCoordDerivPlus (matCoordDerivMinus (projMatrix φ)) x, projMatrix φ x⁆ +
        ⁅matCoordDerivMinus (projMatrix φ) x, matCoordDerivPlus (projMatrix φ) x⁆ := by
    have hfn : projCurrentMinus φ =
        fun y ↦ ⁅matCoordDerivMinus (projMatrix φ) y, projMatrix φ y⁆ :=
      funext fun y ↦ projCurrentMinus_eq_commutator φ y
    rw [hfn]
    exact matCoordDerivPlus_commutator hdPm_diff hP_diff
  have hkp_eq : matCoordDerivMinus (projCurrentPlus φ) x =
      ⁅matCoordDerivMinus (matCoordDerivPlus (projMatrix φ)) x, projMatrix φ x⁆ +
        ⁅matCoordDerivPlus (projMatrix φ) x, matCoordDerivMinus (projMatrix φ) x⁆ := by
    have hfn : projCurrentPlus φ =
        fun y ↦ ⁅matCoordDerivPlus (projMatrix φ) y, projMatrix φ y⁆ :=
      funext fun y ↦ projCurrentPlus_eq_commutator φ y
    rw [hfn]
    exact matCoordDerivMinus_commutator hdPp_diff hP_diff
  have hcurl : (1 / 2 : ℂ) • (matCoordDerivPlus (projCurrentMinus φ) x -
      matCoordDerivMinus (projCurrentPlus φ) x) =
      ⁅matCoordDerivMinus (projMatrix φ) x, matCoordDerivPlus (projMatrix φ) x⁆ := by
    rw [hkm_eq, hkp_eq, matCoordDerivPlus_comm_matCoordDerivMinus hP_cd]
    ext i j
    simp only [Ring.lie_def, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [hcurl]
  have hp_orth : inner ℂ (φ x) (covDerivPlus φ x) = 0 := by
    rw [covDerivPlus_def, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have hm_orth : inner ℂ (φ x) (covDerivMinus φ x) = 0 := by
    rw [covDerivMinus_def, inner_smul_right, inner_add_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have hp_orth' : inner ℂ (covDerivPlus φ x) (φ x) = 0 := by
    rw [← inner_conj_symm, hp_orth, map_zero]
  have hm_orth' : inner ℂ (covDerivMinus φ x) (φ x) = 0 := by
    rw [← inner_conj_symm, hm_orth, map_zero]
  have hKpm : projCurrentPlus φ x * projCurrentMinus φ x =
      -rankOneMat (covDerivPlus φ x) (covDerivPlus φ x) -
        inner ℂ (covDerivMinus φ x) (covDerivMinus φ x) • projMatrix φ x := by
    rw [projCurrentPlus_eq_rankOneMat hφx hunit, projCurrentMinus_eq_rankOneMat hφx hunit,
      sub_mul, mul_sub, mul_sub, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
      rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hm_orth, hm_orth',
      inner_multiplet_self, hx, Complex.ofReal_one, projMatrix_def]
    simp only [zero_smul, one_smul, sub_zero, zero_sub]
  have hKmp : projCurrentMinus φ x * projCurrentPlus φ x =
      -rankOneMat (covDerivMinus φ x) (covDerivMinus φ x) -
        inner ℂ (covDerivPlus φ x) (covDerivPlus φ x) • projMatrix φ x := by
    rw [projCurrentMinus_eq_rankOneMat hφx hunit, projCurrentPlus_eq_rankOneMat hφx hunit,
      sub_mul, mul_sub, mul_sub, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
      rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hp_orth, hp_orth',
      inner_multiplet_self, hx, Complex.ofReal_one, projMatrix_def]
    simp only [zero_smul, one_smul, sub_zero, zero_sub]
  have hdmp : matCoordDerivMinus (projMatrix φ) x * matCoordDerivPlus (projMatrix φ) x =
      rankOneMat (covDerivMinus φ x) (covDerivMinus φ x) +
        inner ℂ (covDerivPlus φ x) (covDerivPlus φ x) • projMatrix φ x := by
    rw [matCoordDerivMinus_projMatrix_eq hφx hunit, matCoordDerivPlus_projMatrix_eq hφx hunit,
      add_mul, mul_add, mul_add, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
      rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hp_orth, hp_orth',
      inner_multiplet_self, hx, Complex.ofReal_one, projMatrix_def]
    simp
  have hdpm : matCoordDerivPlus (projMatrix φ) x * matCoordDerivMinus (projMatrix φ) x =
      rankOneMat (covDerivPlus φ x) (covDerivPlus φ x) +
        inner ℂ (covDerivMinus φ x) (covDerivMinus φ x) • projMatrix φ x := by
    rw [matCoordDerivPlus_projMatrix_eq hφx hunit, matCoordDerivMinus_projMatrix_eq hφx hunit,
      add_mul, mul_add, mul_add, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
      rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hm_orth, hm_orth',
      inner_multiplet_self, hx, Complex.ofReal_one, projMatrix_def]
    simp
  rw [Ring.lie_def, Ring.lie_def, hKpm, hKmp, hdmp, hdpm]
  abel

/-- Lax connection $L_+ = \frac{2}{1 + z} K_+$ (Eq. (2.55)). -/
def cpnLaxPlus (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    Matrix (Fin N) (Fin N) ℂ :=
  (2 / (1 + z)) • projCurrentPlus φ x

/-- Lax connection $L_- = \frac{2}{1 - z} K_-$ (Eq. (2.55)). -/
def cpnLaxMinus (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    Matrix (Fin N) (Fin N) ℂ :=
  (2 / (1 - z)) • projCurrentMinus φ x

theorem cpnLaxPlus_def (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLaxPlus z φ x = (2 / (1 + z)) • projCurrentPlus φ x := by rfl

theorem cpnLaxMinus_def (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLaxMinus z φ x = (2 / (1 - z)) • projCurrentMinus φ x := by rfl

/-- Zero-curvature identity:
$\partial_+ L_- - \partial_- L_+ - \comm{L_+}{L_-} =
\frac{2z}{1 - z^2} (\partial_+ K_- + \partial_- K_+)$ for $z \neq \pm 1$. -/
theorem cpnLax_curvature_eq {z : ℂ} (hzp : 1 + z ≠ 0) (hzm : 1 - z ≠ 0)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    matCoordDerivPlus (cpnLaxMinus z φ) x - matCoordDerivMinus (cpnLaxPlus z φ) x -
        ⁅cpnLaxPlus z φ x, cpnLaxMinus z φ x⁆ =
      (2 * z / (1 - z ^ 2)) •
        (matCoordDerivPlus (projCurrentMinus φ) x +
          matCoordDerivMinus (projCurrentPlus φ) x) := by
  have hP_cd : MatContDiffAt (projMatrix φ) x := matContDiffAt_projMatrix hφ
  have hK_diff : ∀ μ : Fin 2, MatDifferentiableAt (projCurrent μ φ) x := fun μ ↦ by
    have hfn : projCurrent μ φ = fun y ↦ ⁅matCoordDeriv μ (projMatrix φ) y, projMatrix φ y⁆ :=
      funext fun y ↦ projCurrent_def μ φ y
    rw [hfn]
    exact matDifferentiableAt_commutator (matDifferentiableAt_matCoordDeriv hP_cd μ)
      (matDifferentiableAt_of_matContDiffAt hP_cd)
  have hkm_diff : MatDifferentiableAt (projCurrentMinus φ) x := by
    have hfn : projCurrentMinus φ =
        fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) :=
      funext fun y ↦ projCurrentMinus_def φ y
    rw [hfn]
    exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
      (matDifferentiableAt_add (hK_diff 0) (matDifferentiableAt_const_smul Complex.I (hK_diff 1)))
  have hkp_diff : MatDifferentiableAt (projCurrentPlus φ) x := by
    have hfn : projCurrentPlus φ =
        fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y - Complex.I • projCurrent 1 φ y) :=
      funext fun y ↦ projCurrentPlus_def φ y
    rw [hfn]
    exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
      (matDifferentiableAt_sub (hK_diff 0) (matDifferentiableAt_const_smul Complex.I (hK_diff 1)))
  have hLm : cpnLaxMinus z φ = fun y ↦ (2 / (1 - z)) • projCurrentMinus φ y :=
    funext fun y ↦ cpnLaxMinus_def z φ y
  have hLp : cpnLaxPlus z φ = fun y ↦ (2 / (1 + z)) • projCurrentPlus φ y :=
    funext fun y ↦ cpnLaxPlus_def z φ y
  rw [hLm, hLp, matCoordDerivPlus_const_smul _ hkm_diff, matCoordDerivMinus_const_smul _ hkp_diff,
    ← hLm, ← hLp, cpnLaxPlus_def, cpnLaxMinus_def]
  have hcomm_smul : ⁅(2 / (1 + z)) • projCurrentPlus φ x,
      (2 / (1 - z)) • projCurrentMinus φ x⁆ =
      ((2 / (1 + z)) * (2 / (1 - z))) • ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ := by
    rw [Ring.lie_def, Ring.lie_def]
    ext i j; simp; ring
  rw [hcomm_smul, projCurrent_commutator_eq_half_curl hφ hunit]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hz2 : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [hz2]
  field_simp [hzp, hzm]
  ring

/-- Lax zero-curvature equivalence: for $z \notin \{0, 1, -1\}$, flatness of $(L_+, L_-)$
is equivalent to `cpnEOM`. -/
theorem cpnLax_flat_iff_cpnEOM {z : ℂ} (hz0 : z ≠ 0) (hzp : 1 + z ≠ 0) (hzm : 1 - z ≠ 0)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    matCoordDerivPlus (cpnLaxMinus z φ) x - matCoordDerivMinus (cpnLaxPlus z φ) x -
        ⁅cpnLaxPlus z φ x, cpnLaxMinus z φ x⁆ = 0 ↔ cpnEOM φ x := by
  rw [cpnLax_curvature_eq hzp hzm hφ hunit, smul_eq_zero, ← projCurrentPM_div_iff_cpnEOM hφ hunit]
  have hcoeff : 2 * z / (1 - z ^ 2) ≠ 0 := by
    have hz2 : 1 - z ^ 2 ≠ 0 := by
      rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
      exact mul_ne_zero hzp hzm
    exact div_ne_zero (mul_ne_zero two_ne_zero hz0) hz2
  simp [hcoeff]

/-- Chiral projector condition $P \partial_+ P = 0 \iff D_- \phi = 0$ (Eq. (2.57)). -/
theorem projMatrix_mul_matCoordDerivPlus_eq_zero_iff {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    projMatrix φ x * matCoordDerivPlus (projMatrix φ) x = 0 ↔ covDerivMinus φ x = 0 := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hne : φ x ≠ 0 := norm_ne_zero_iff.mp (by
    intro h0; rw [h0, zero_pow two_ne_zero] at hx; norm_num at hx)
  have hp_orth : inner ℂ (φ x) (covDerivPlus φ x) = 0 := by
    rw [covDerivPlus_def, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  rw [matCoordDerivPlus_projMatrix_eq hφ hunit, projMatrix_def, mul_add,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hp_orth, inner_multiplet_self, hx,
    Complex.ofReal_one, zero_smul, one_smul, zero_add]
  exact ⟨rankOneMat_eq_zero_of_left_ne_zero hne, fun h ↦ by rw [h, rankOneMat_zero_right]⟩

/-- Anti-chiral projector condition $P \partial_- P = 0 \iff D_+ \phi = 0$ (Eq. (2.57)). -/
theorem projMatrix_mul_matCoordDerivMinus_eq_zero_iff {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    projMatrix φ x * matCoordDerivMinus (projMatrix φ) x = 0 ↔ covDerivPlus φ x = 0 := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hne : φ x ≠ 0 := norm_ne_zero_iff.mp (by
    intro h0; rw [h0, zero_pow two_ne_zero] at hx; norm_num at hx)
  have hm_orth : inner ℂ (φ x) (covDerivMinus φ x) = 0 := by
    rw [covDerivMinus_def, inner_smul_right, inner_add_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  rw [matCoordDerivMinus_projMatrix_eq hφ hunit, projMatrix_def, mul_add,
    rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hm_orth, inner_multiplet_self, hx,
    Complex.ofReal_one, zero_smul, one_smul, zero_add]
  exact ⟨rankOneMat_eq_zero_of_left_ne_zero hne, fun h ↦ by rw [h, rankOneMat_zero_right]⟩

end CurrentsAndLaxPair

end

end Papers.arxiv_2509_05081
