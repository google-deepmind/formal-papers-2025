module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NavierSlip.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2512_23946.BilinearOperator
public import Papers.arxiv_2512_23946.CriticalViscosity
public import Papers.arxiv_2512_23946.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp Growth Rate Inequality on the Periodic Slab

Formalizes $\Lambda = \sup_{k \in L^{-1}\mathbb{Z}\setminus\{0\}} \lambda_1(k)$
(`\eqref{GrowthRate}`), uniform Rayleigh upper bounds, high-wavenumber negativity, finite-lattice
attainment of $\Lambda$, full 2D Proposition 4.1 (`\label{PropSharpGrowthRate}`, Eq.
`\eqref{eq:4.27}`, `Navier-revision.tex`, lines 593–600) via horizontal Fourier decomposition
(`AddCircle`) and Parseval's identity under `NavierSlip.HasZeroHorizMean`, and
`counterexample_constant_shear_growth_rate` on $(1, 0)$.

## Source correspondence

- Definition (`Navier-revision.tex` (`arXiv:2512.23946v2`),
  `\eqref{GrowthRate}`, line 507): `rayleighGrowth1D`, `firstGrowthRate`, `maxGrowthRate`,
  `bddAbove_growthRates_over_lattice`, `exists_maxGrowthRate`.
- Proposition 4.1 (`\label{PropSharpGrowthRate}`, Eq. `\eqref{eq:4.27}`, `Navier-revision.tex`,
  lines 593–600): `modewise_slab_energy_le`, `complex_modewise_slab_energy_le`,
  `propSharpGrowthRate`, `propSharpGrowthRate_maxGrowthRate`, `propSharpGrowthRate_periodicCell`.

## Formalization notes

- Proposition 4.1 (`\label{PropSharpGrowthRate}`, `\eqref{eq:4.27}`, `Navier-revision.tex`,
  lines 593–600) omits the horizontal zero-mean condition
  $\int_{2\pi L \mathbb{T}} w_1(x_1, x_2)\,dx_1 = 0$, witnessed by
  `counterexample_constant_shear_growth_rate` on $\mathbf{w} = (1, 0)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Filter MeasureTheory Set Complex
open scoped Interval ContDiff Topology ENNReal NNReal

/-! ### 1D Rayleigh quotient, `firstGrowthRate`, `maxGrowthRate`, and attainment -/

/-- 1D Rayleigh quotient on $\tilde{H}^2((-1, 1))$ (`\label{PropLambda1}`). -/
def rayleighGrowth1D (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ : H2ZeroSlab) : ℝ :=
  (Ξ.1 * (ϕ.deriv (-1)) ^ 2 + Ξ.2 * (ϕ.deriv 1) ^ 2 -
    μ * ∫ x in (-1 : ℝ)..1,
      (((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2 + 2 * k ^ 2 * (ϕ.deriv x) ^ 2 + k ^ 4 * (ϕ.val x) ^ 2)) /
  ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2)

theorem rayleighGrowth1D_def (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ : H2ZeroSlab) :
    rayleighGrowth1D k μ Ξ ϕ =
      (Ξ.1 * (ϕ.deriv (-1)) ^ 2 + Ξ.2 * (ϕ.deriv 1) ^ 2 -
        μ * ∫ x in (-1 : ℝ)..1, (((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2 +
          2 * k ^ 2 * (ϕ.deriv x) ^ 2 + k ^ 4 * (ϕ.val x) ^ 2)) /
      ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2) := by rfl

/-- Equivalence between `rayleighGrowth1D` and `navierBilinearForm / dirichletForm`. -/
theorem rayleighGrowth1D_eq_navierBilinearForm_div_dirichletForm
    (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ : H2ZeroSlab) :
    rayleighGrowth1D k μ Ξ ϕ = navierBilinearForm k μ Ξ ϕ ϕ / dirichletForm k ϕ ϕ := by
  rw [rayleighGrowth1D_def, navierBilinearForm_def, dirichletForm_def]
  simp only [sq, mul_assoc]; ring

/-- Variational first growth rate $\lambda_1(k)$ over nonzero $\phi \in \tilde{H}^2((-1, 1))$. -/
def firstGrowthRate (k μ : ℝ) (Ξ : ℝ × ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ϕ : H2ZeroSlab, ϕ.deriv2Lp ≠ 0 ∧ r = rayleighGrowth1D k μ Ξ ϕ }

theorem firstGrowthRate_def (k μ : ℝ) (Ξ : ℝ × ℝ) :
    firstGrowthRate k μ Ξ =
      sSup { r : ℝ | ∃ ϕ : H2ZeroSlab, ϕ.deriv2Lp ≠ 0 ∧ r = rayleighGrowth1D k μ Ξ ϕ } := by rfl

/-- Characterization of `firstGrowthRate` over all nonzero elements of $\tilde{H}^2((-1, 1))$. -/
theorem firstGrowthRate_eq_rayleigh (k μ : ℝ) (Ξ : ℝ × ℝ) :
    firstGrowthRate k μ Ξ =
      sSup { r : ℝ | ∃ ϕ : H2ZeroSlab, ϕ ≠ 0 ∧ r = rayleighGrowth1D k μ Ξ ϕ } := by
  rw [firstGrowthRate_def]; congr 1; ext r
  simp only [mem_ofPred_eq, H2ZeroSlab.deriv2Lp_ne_zero_iff]

/-- Maximum linear growth rate $\Lambda = \sup_{k \in L^{-1}\mathbb{Z}\setminus\{0\}}
\lambda_1(k)$ from `\eqref{GrowthRate}`. -/
def maxGrowthRate (L μ : ℝ) (Ξ : ℝ × ℝ) : ℝ :=
  sSup { r : ℝ | ∃ n : ℤ, n ≠ 0 ∧ r = firstGrowthRate ((n : ℝ) / L) μ Ξ }

theorem maxGrowthRate_def (L μ : ℝ) (Ξ : ℝ × ℝ) :
    maxGrowthRate L μ Ξ =
      sSup { r : ℝ | ∃ n : ℤ, n ≠ 0 ∧ r = firstGrowthRate ((n : ℝ) / L) μ Ξ } := by rfl

private lemma ii_d2_sq (ϕ : H2ZeroSlab) :
    IntervalIntegrable (fun x : ℝ ↦ ((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le]
  change Integrable (fun x : ℝ ↦ ((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2) slabMeasure1D
  simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using
    (Lp.memLp ϕ.deriv2Lp).integrable_norm_rpow (by norm_num) (by norm_num)
private lemma ii_deriv_sq (ϕ : H2ZeroSlab) :
    IntervalIntegrable (fun x : ℝ ↦ (ϕ.deriv x) ^ 2) volume (-1) 1 :=
  (ϕ.continuousOn_deriv.pow 2).intervalIntegrable_of_Icc neg_one_lt_one_slab.le
private lemma ii_val_sq (ϕ : H2ZeroSlab) :
    IntervalIntegrable (fun x : ℝ ↦ (ϕ.val x) ^ 2) volume (-1) 1 :=
  (ϕ.continuousOn_val.pow 2).intervalIntegrable_of_Icc neg_one_lt_one_slab.le
private lemma exists_ne_zero_H2ZeroSlab : ∃ ϕ : H2ZeroSlab, ϕ ≠ 0 := by
  have hw : ContDiff ℝ 2 (fun x : ℝ ↦ 1 - x ^ 2) := by fun_prop
  refine ⟨H2ZeroSlab.ofContDiff2 hw (by norm_num) (by norm_num), fun h0 ↦ ?_⟩
  have hv := congrArg (fun u : H2ZeroSlab ↦ u.val 0) h0
  rw [H2ZeroSlab.val_ofContDiff2 hw (by norm_num) (by norm_num) (by norm_num),
    H2ZeroSlab.val_zero] at hv; norm_num at hv
private lemma dirichlet_den_pos_of_ne_zero (k : ℝ) {ϕ : H2ZeroSlab} (hϕ : ϕ ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2) :=
  (dirichletForm_def k ϕ ϕ ▸ dirichletForm_pos_of_ne_zero k hϕ).trans_eq
    (intervalIntegral.integral_congr fun _ _ ↦ by ring)
private lemma bulk_energy_pos_of_ne_zero (k : ℝ) {ϕ : H2ZeroSlab} (hϕ : ϕ ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, (((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2 +
      2 * k ^ 2 * (ϕ.deriv x) ^ 2 + k ^ 4 * (ϕ.val x) ^ 2) := by
  have hd2 : 0 < ∫ x in (-1 : ℝ)..1, ((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2 := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one_slab.le, integral_Ioc_eq_integral_Ioo]
    have hnsq := sq_pos_of_pos (norm_pos_iff.mpr (H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hϕ))
    rw [← Lp.integral_norm_sq_eq_norm_sq] at hnsq
    exact hnsq.trans_eq (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq_abs]))
  exact hd2.trans_le (intervalIntegral.integral_mono_on neg_one_lt_one_slab.le (ii_d2_sq ϕ)
    (((ii_d2_sq ϕ).add ((ii_deriv_sq ϕ).const_mul _)).add ((ii_val_sq ϕ).const_mul _))
    fun _ _ ↦ le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))

/-- Uniform upper bound for `rayleighGrowth1D k μ Ξ ϕ` across all $k \in \mathbb{R}$
and nonzero $\phi \in \tilde{H}^2((-1, 1))$, with explicit high-$|k|$ decay $-\mu k^2$. -/
theorem rayleighGrowth1D_le_uniform {k μ : ℝ} {Ξ : ℝ × ℝ} {ϕ : H2ZeroSlab}
    (hμ : 0 < μ) (hϕ : ϕ ≠ 0) :
    rayleighGrowth1D k μ Ξ ϕ ≤
      (max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ) - μ * k ^ 2 := by
  set B := max |Ξ.1| |Ξ.2| + 1; have hB : 0 < B := by positivity
  set I2 := ∫ x in (-1 : ℝ)..1, ((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2
  set I1 := ∫ x in (-1 : ℝ)..1, (ϕ.deriv x) ^ 2; set I0 := ∫ x in (-1 : ℝ)..1, (ϕ.val x) ^ 2
  have hsq : ∀ f : ℝ → ℝ, 0 ≤ ∫ x in (-1 : ℝ)..1, (f x) ^ 2 :=
    fun _ ↦ intervalIntegral.integral_nonneg neg_one_lt_one_slab.le fun _ _ ↦ sq_nonneg _
  have hB_bd : Ξ.1 * ϕ.deriv (-1) ^ 2 + Ξ.2 * ϕ.deriv 1 ^ 2 ≤
      B * (ϕ.deriv 1 ^ 2 + ϕ.deriv (-1) ^ 2) := by
    nlinarith [le_abs_self Ξ.1, le_abs_self Ξ.2, le_max_left |Ξ.1| |Ξ.2|,
      le_max_right |Ξ.1| |Ξ.2|, sq_nonneg (ϕ.deriv 1), sq_nonneg (ϕ.deriv (-1))]
  have hB_mul :
      B * (ϕ.deriv 1 ^ 2 + ϕ.deriv (-1) ^ 2) ≤ (μ / 2) * I2 + B * (1 + 8 * B / μ) * I1 :=
    (mul_le_mul_of_nonneg_left (ϕ.deriv_trace_sq_le (by positivity : 0 < μ / (2 * B)))
      hB.le).trans_eq (by dsimp [I2, I1]; field_simp [hB.ne', hμ.ne']; ring)
  have hbulk : ∫ x in (-1 : ℝ)..1, (((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2 + 2 * k ^ 2 * (ϕ.deriv x) ^ 2 +
        k ^ 4 * (ϕ.val x) ^ 2) = I2 + 2 * k ^ 2 * I1 + k ^ 4 * I0 := by
    rw [intervalIntegral.integral_add ((ii_d2_sq ϕ).add ((ii_deriv_sq ϕ).const_mul _))
      ((ii_val_sq ϕ).const_mul _), intervalIntegral.integral_add (ii_d2_sq ϕ)
      ((ii_deriv_sq ϕ).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hden :
      ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2) = I1 + k ^ 2 * I0 := by
    rw [intervalIntegral.integral_add (ii_deriv_sq ϕ) ((ii_val_sq ϕ).const_mul _),
      intervalIntegral.integral_const_mul]
  rw [rayleighGrowth1D_def, hbulk, hden, div_le_iff₀ (hden ▸ dirichlet_den_pos_of_ne_zero k hϕ)]
  nlinarith [mul_nonneg (by positivity : 0 ≤ B * (1 + 8 * B / μ)) (mul_nonneg (sq_nonneg k)
      (hsq ϕ.val)), mul_nonneg (mul_nonneg hμ.le (sq_nonneg k)) (hsq ϕ.deriv),
    mul_nonneg (by positivity : 0 ≤ μ / 2) (hsq (ϕ.deriv2Lp : ℝ → ℝ))]

/-- Boundedness above of the 1D Rayleigh quotient set defining `firstGrowthRate`. -/
theorem bddAbove_firstGrowthRate {k μ : ℝ} {Ξ : ℝ × ℝ} (hμ : 0 < μ) :
    BddAbove { r : ℝ | ∃ ϕ : H2ZeroSlab, ϕ.deriv2Lp ≠ 0 ∧ r = rayleighGrowth1D k μ Ξ ϕ } :=
  ⟨(max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ) - μ * k ^ 2, fun _ ⟨_, hϕ, hr⟩ ↦
    hr ▸ rayleighGrowth1D_le_uniform hμ (H2ZeroSlab.deriv2Lp_ne_zero_iff.mp hϕ)⟩

/-- Any nonzero $\phi \in \tilde{H}^2((-1, 1))$ satisfies
`rayleighGrowth1D k μ Ξ ϕ ≤ firstGrowthRate k μ Ξ` when $\mu > 0$. -/
theorem rayleighGrowth1D_le_firstGrowthRate {k μ : ℝ} {Ξ : ℝ × ℝ} {ϕ : H2ZeroSlab}
    (hμ : 0 < μ) (hϕ : ϕ ≠ 0) : rayleighGrowth1D k μ Ξ ϕ ≤ firstGrowthRate k μ Ξ :=
  le_csSup (bddAbove_firstGrowthRate hμ) ⟨ϕ, H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hϕ, rfl⟩

/-- Uniform quadratic-decay upper bound on `firstGrowthRate k μ Ξ` for $\mu > 0$. -/
theorem firstGrowthRate_le_uniform {k μ : ℝ} {Ξ : ℝ × ℝ} (hμ : 0 < μ) :
    firstGrowthRate k μ Ξ ≤
      (max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ) - μ * k ^ 2 := by
  obtain ⟨ϕ₀, hϕ₀⟩ := exists_ne_zero_H2ZeroSlab
  exact csSup_le ⟨_, ϕ₀, H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hϕ₀, rfl⟩ fun _ ⟨_, hϕ, hr⟩ ↦
    hr ▸ rayleighGrowth1D_le_uniform hμ (H2ZeroSlab.deriv2Lp_ne_zero_iff.mp hϕ)

/-- High-wavenumber negativity: once $k^2$ exceeds the trace-Poincaré threshold,
`firstGrowthRate k μ Ξ < 0`. -/
theorem firstGrowthRate_neg_of_sq_gt {k μ : ℝ} {Ξ : ℝ × ℝ} (hμ : 0 < μ)
    (hk : (max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ) / μ < k ^ 2) :
    firstGrowthRate k μ Ξ < 0 := by
  linarith [firstGrowthRate_le_uniform (k := k) (Ξ := Ξ) hμ, (div_lt_iff₀' hμ).mp hk]

/-- Strict positivity of `firstGrowthRate k μ Ξ` in the $k$-subcritical regime
$0 < \mu < \mu_c(k, \Xi)$. -/
theorem firstGrowthRate_pos_of_lt_muCritK {k μ : ℝ} {Ξ : ℝ × ℝ}
    (hk : 0 < k) (hμ : 0 < μ) (hμc : μ < muCritK k Ξ) : 0 < firstGrowthRate k μ Ξ := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_extremal_muCritK hk Ξ
  refine lt_of_lt_of_le ?_ (rayleighGrowth1D_le_firstGrowthRate hμ hu_ne)
  rw [rayleighGrowth1D_def, hu_eq, ← sub_mul]
  exact div_pos (mul_pos (sub_pos.mpr hμc) (bulk_energy_pos_of_ne_zero k hu_ne))
    (dirichlet_den_pos_of_ne_zero k hu_ne)

/-- Boundedness above of `{firstGrowthRate (n / L) μ Ξ | n ≠ 0}` over the nonzero lattice. -/
theorem bddAbove_growthRates_over_lattice {L μ : ℝ} {Ξ : ℝ × ℝ} (hμ : 0 < μ) :
    BddAbove { r : ℝ | ∃ n : ℤ, n ≠ 0 ∧ r = firstGrowthRate ((n : ℝ) / L) μ Ξ } :=
  ⟨(max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ), fun _ ⟨n, _, hr⟩ ↦ by
    linarith [firstGrowthRate_le_uniform (k := (n : ℝ) / L) (Ξ := Ξ) hμ,
      show (0 : ℝ) ≤ μ * ((n : ℝ) / L) ^ 2 by positivity]⟩

/-- For every nonzero integer $n$, `firstGrowthRate (n / L) μ Ξ ≤ maxGrowthRate L μ Ξ`. -/
theorem firstGrowthRate_le_maxGrowthRate {L μ : ℝ} {Ξ : ℝ × ℝ}
    (hμ : 0 < μ) {n : ℤ} (hn : n ≠ 0) :
    firstGrowthRate ((n : ℝ) / L) μ Ξ ≤ maxGrowthRate L μ Ξ :=
  le_csSup (bddAbove_growthRates_over_lattice hμ) ⟨n, hn, rfl⟩

/-- Attainment of `maxGrowthRate L μ Ξ` at a nonzero integer wavenumber $n \in \mathbb{Z}
\setminus \{0\}$ whenever $L > 0$ and $\mu > 0$. -/
theorem exists_maxGrowthRate_attained {L μ : ℝ} {Ξ : ℝ × ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    ∃ n : ℤ, n ≠ 0 ∧ maxGrowthRate L μ Ξ = firstGrowthRate ((n : ℝ) / L) μ Ξ := by
  set C₀ := (max |Ξ.1| |Ξ.2| + 1) * (1 + 8 * (max |Ξ.1| |Ξ.2| + 1) / μ)
  set M₁ := firstGrowthRate ((1 : ℤ) / L) μ Ξ
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (L * (max ((C₀ - M₁) / μ) 0 + 1)))
  have hN_sq : (C₀ - M₁) / μ < ((N : ℝ) / L) ^ 2 := by
    have hNL : max ((C₀ - M₁) / μ) 0 + 1 ≤ (N : ℝ) / L := (le_div_iff₀ hL).mpr
      (by rw [mul_comm]; exact (le_max_right (1 : ℝ) _).trans hN_gt.le)
    nlinarith [le_max_left ((C₀ - M₁) / μ) 0, le_max_right ((C₀ - M₁) / μ) 0]
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
  have h1S : (1 : ℤ) ∈ S := Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_Icc.mpr ⟨by omega,
    by exact_mod_cast ((le_max_left _ _).trans hN_gt.le)⟩⟩
  obtain ⟨n₀, hn₀_mem, hn₀_max⟩ :=
    S.exists_max_image (fun n : ℤ ↦ firstGrowthRate ((n : ℝ) / L) μ Ξ) ⟨1, h1S⟩
  refine ⟨n₀, (Finset.mem_erase.mp hn₀_mem).1, le_antisymm (csSup_le ⟨_, n₀,
    (Finset.mem_erase.mp hn₀_mem).1, rfl⟩ fun _ ⟨n, hn, hr⟩ ↦ hr ▸ ?_)
    (firstGrowthRate_le_maxGrowthRate hμ (Finset.mem_erase.mp hn₀_mem).1)⟩
  by_cases hnS : n ∈ S
  · exact hn₀_max n hnS
  · have hnot : (n : ℝ) < -(N : ℝ) ∨ (N : ℝ) < (n : ℝ) := by
      by_contra! h; exact hnS (Finset.mem_erase.mpr ⟨hn, Finset.mem_Icc.mpr
        ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩⟩)
    have hsq : ((N : ℝ) / L) ^ 2 ≤ ((n : ℝ) / L) ^ 2 := by
      rw [div_pow, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hL)]
      rcases hnot with h | h <;> nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    dsimp [C₀, M₁] at hN_sq
    linarith [firstGrowthRate_le_uniform (k := (n : ℝ) / L) (Ξ := Ξ) hμ, hn₀_max 1 h1S,
      ((div_lt_iff₀' hμ).mp hN_sq).trans_le (mul_le_mul_of_nonneg_left hsq hμ.le)]

/-- Complete characterization of `maxGrowthRate L μ Ξ`: positivity in the subcritical regime
$\mu < \mu_c(1/L, \Xi)$, attainment on $L^{-1}\mathbb{Z}\setminus\{0\}$, and upper bound. -/
theorem exists_maxGrowthRate {L μ : ℝ} {Ξ : ℝ × ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμc : μ < muCritK (1 / L) Ξ) :
    0 < maxGrowthRate L μ Ξ ∧
      (∃ n : ℤ, n ≠ 0 ∧ maxGrowthRate L μ Ξ = firstGrowthRate ((n : ℝ) / L) μ Ξ) ∧
      (∀ n : ℤ, n ≠ 0 → firstGrowthRate ((n : ℝ) / L) μ Ξ ≤ maxGrowthRate L μ Ξ) :=
  ⟨(show 0 < firstGrowthRate ((1 : ℤ) / L) μ Ξ by
      simpa using firstGrowthRate_pos_of_lt_muCritK (div_pos one_pos hL) hμ hμc).trans_le
    (firstGrowthRate_le_maxGrowthRate hμ one_ne_zero),
    exists_maxGrowthRate_attained hL hμ, fun _ hn ↦ firstGrowthRate_le_maxGrowthRate hμ hn⟩

/-! ### Modewise 1D slab energy inequalities -/

/-- Modewise algebraic energy identity for a divergence-free Fourier mode with wavenumber
$k \ne 0$, vertical profile $\phi \in \tilde{H}^2((-1, 1))$, and horizontal profile
$\psi = -\phi'/k$. -/
theorem modewise_slab_energy_le {k μ Λ : ℝ} {Ξ : ℝ × ℝ} {ϕ : H2ZeroSlab} (hk : k ≠ 0)
    (hden_pos : 0 < ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2))
    (hray : rayleighGrowth1D k μ Ξ ϕ ≤ Λ) :
    let ψ := fun x : ℝ ↦ -ϕ.deriv x / k
    let ψ' := fun x : ℝ ↦ -(ϕ.deriv2Lp : ℝ → ℝ) x / k
    Ξ.2 * (ψ 1) ^ 2 + Ξ.1 * (ψ (-1)) ^ 2 -
        μ * ∫ x in (-1 : ℝ)..1,
          (k ^ 2 * (ψ x) ^ 2 + (ψ' x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2 + (ϕ.deriv x) ^ 2) ≤
      Λ * ∫ x in (-1 : ℝ)..1, ((ψ x) ^ 2 + (ϕ.val x) ^ 2) := by
  dsimp only
  have h1 : ∫ x in (-1 : ℝ)..1, (k ^ 2 * (-ϕ.deriv x / k) ^ 2 +
        (-(ϕ.deriv2Lp : ℝ → ℝ) x / k) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2 + (ϕ.deriv x) ^ 2) =
      (k ^ 2)⁻¹ * ∫ x in (-1 : ℝ)..1, (((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2 +
        2 * k ^ 2 * (ϕ.deriv x) ^ 2 + k ^ 4 * (ϕ.val x) ^ 2) :=
    (intervalIntegral.integral_congr fun _ _ ↦ by simp only [div_pow, neg_sq]; field_simp; ring)
      |>.trans (intervalIntegral.integral_const_mul _ _)
  have h2 : ∫ x in (-1 : ℝ)..1, ((-ϕ.deriv x / k) ^ 2 + (ϕ.val x) ^ 2) =
      (k ^ 2)⁻¹ * ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2) :=
    (intervalIntegral.integral_congr fun _ _ ↦ by simp only [div_pow, neg_sq]; field_simp).trans
      (intervalIntegral.integral_const_mul _ _)
  have hb : Ξ.2 * (-ϕ.deriv 1 / k) ^ 2 + Ξ.1 * (-ϕ.deriv (-1) / k) ^ 2 =
      (k ^ 2)⁻¹ * (Ξ.1 * (ϕ.deriv (-1)) ^ 2 + Ξ.2 * (ϕ.deriv 1) ^ 2) := by field_simp; ring
  have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mp
    (rayleighGrowth1D_def k μ Ξ ϕ ▸ hray)) (inv_nonneg.mpr (sq_nonneg k))
  rw [hb, h1, h2]; linarith

private lemma ii_mode_bulk (k : ℝ) (ϕ : H2ZeroSlab) :
    IntervalIntegrable (fun x : ℝ ↦ k ^ 2 * (-ϕ.deriv x / k) ^ 2 +
      (-(ϕ.deriv2Lp : ℝ → ℝ) x / k) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2 + (ϕ.deriv x) ^ 2)
      volume (-1) 1 :=
  (((((ϕ.continuousOn_deriv.neg.div_const k).pow 2).intervalIntegrable_of_Icc
    neg_one_lt_one_slab.le).const_mul _).add
    ((show (fun x : ℝ ↦ (-(ϕ.deriv2Lp : ℝ → ℝ) x / k) ^ 2) = fun x ↦ (k ^ 2)⁻¹ *
        ((ϕ.deriv2Lp : ℝ → ℝ) x) ^ 2 from funext fun x ↦ by rw [div_pow, neg_sq]; ring) ▸
      (ii_d2_sq ϕ).const_mul _) |>.add ((ii_val_sq ϕ).const_mul _)).add (ii_deriv_sq ϕ)
private def modeSlabIneq (k μ Λ : ℝ) (Ξ : ℝ × ℝ) (ϕ : H2ZeroSlab) : Prop :=
  Ξ.2 * (-ϕ.deriv 1 / k) ^ 2 + Ξ.1 * (-ϕ.deriv (-1) / k) ^ 2 -
    μ * ∫ x in (-1 : ℝ)..1, (k ^ 2 * (-ϕ.deriv x / k) ^ 2 +
      (-(ϕ.deriv2Lp : ℝ → ℝ) x / k) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2 + (ϕ.deriv x) ^ 2) ≤
  Λ * ∫ x in (-1 : ℝ)..1, ((-ϕ.deriv x / k) ^ 2 + (ϕ.val x) ^ 2)
private lemma modewise_slab_energy_le_of_firstGrowthRate {k μ Λ : ℝ} {Ξ : ℝ × ℝ}
    {ϕ : H2ZeroSlab} (hμ : 0 < μ) (hk : k ≠ 0) (hΛ : firstGrowthRate k μ Ξ ≤ Λ) :
    modeSlabIneq k μ Λ Ξ ϕ := by
  by_cases hϕ : ϕ = 0
  · subst hϕ; dsimp only [modeSlabIneq]
    have hz : ∫ x in (-1 : ℝ)..1, (k ^ 2 * (-(0 : H2ZeroSlab).deriv x / k) ^ 2 +
        (-((0 : H2ZeroSlab).deriv2Lp : ℝ → ℝ) x / k) ^ 2 +
        k ^ 2 * ((0 : H2ZeroSlab).val x) ^ 2 + ((0 : H2ZeroSlab).deriv x) ^ 2) = 0 := by
      rw [H2ZeroSlab.deriv2Lp_zero, intervalIntegral.integral_of_le neg_one_lt_one_slab.le,
        integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 slabMeasure1D] with x hx; rw [hx]; simp)
    rw [hz]; simp
  · exact modewise_slab_energy_le hk (dirichlet_den_pos_of_ne_zero k hϕ)
      ((rayleighGrowth1D_le_firstGrowthRate hμ hϕ).trans hΛ)
private lemma norm_sq_neg_sub_I_div {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    ‖(-(a : ℂ) - Complex.I * (b : ℂ)) / (Complex.I * k)‖ ^ 2 = (-a / k) ^ 2 + (-b / k) ^ 2 := by
  rw [norm_div, div_pow, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, show ‖(-(a : ℂ) - Complex.I * (b : ℂ))‖ ^ 2 = a ^ 2 + b ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring]; field_simp [hk]
private lemma norm_sq_add_I (a b : ℝ) : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
private lemma complex_modewise_slab_energy_le_aux {k μ Λ : ℝ} {Ξ : ℝ × ℝ}
    {ϕRe ϕIm : H2ZeroSlab} (hk : k ≠ 0)
    (hRe : modeSlabIneq k μ Λ Ξ ϕRe) (hIm : modeSlabIneq k μ Λ Ξ ϕIm) :
    let w1 := fun x : ℝ ↦ (-(ϕRe.deriv x : ℂ) - Complex.I * (ϕIm.deriv x : ℂ)) / (Complex.I * k)
    let w1' := fun x : ℝ ↦ (-((ϕRe.deriv2Lp : ℝ → ℝ) x : ℂ) -
      Complex.I * ((ϕIm.deriv2Lp : ℝ → ℝ) x : ℂ)) / (Complex.I * k)
    let w2 := fun x : ℝ ↦ (ϕRe.val x : ℂ) + Complex.I * (ϕIm.val x : ℂ)
    let w2' := fun x : ℝ ↦ (ϕRe.deriv x : ℂ) + Complex.I * (ϕIm.deriv x : ℂ)
    Ξ.2 * ‖w1 1‖ ^ 2 + Ξ.1 * ‖w1 (-1)‖ ^ 2 - μ * ∫ x in (-1 : ℝ)..1,
        (k ^ 2 * ‖w1 x‖ ^ 2 + ‖w1' x‖ ^ 2 + k ^ 2 * ‖w2 x‖ ^ 2 + ‖w2' x‖ ^ 2) ≤
      Λ * ∫ x in (-1 : ℝ)..1, (‖w1 x‖ ^ 2 + ‖w2 x‖ ^ 2) := by
  dsimp only [modeSlabIneq] at hRe hIm; dsimp only
  simp_rw [norm_sq_neg_sub_I_div hk, norm_sq_add_I]
  have iil (ϕ : H2ZeroSlab) :=
    (((ϕ.continuousOn_deriv.neg.div_const k).pow 2).intervalIntegrable_of_Icc
      neg_one_lt_one_slab.le).add (ii_val_sq ϕ)
  rw [show ∫ x in (-1 : ℝ)..1, (k ^ 2 * ((-ϕRe.deriv x / k) ^ 2 + (-ϕIm.deriv x / k) ^ 2) +
        ((-(ϕRe.deriv2Lp : ℝ → ℝ) x / k) ^ 2 + (-(ϕIm.deriv2Lp : ℝ → ℝ) x / k) ^ 2) +
        k ^ 2 * (ϕRe.val x ^ 2 + ϕIm.val x ^ 2) + (ϕRe.deriv x ^ 2 + ϕIm.deriv x ^ 2)) =
      (∫ x in (-1 : ℝ)..1, (k ^ 2 * (-ϕRe.deriv x / k) ^ 2 +
        (-(ϕRe.deriv2Lp : ℝ → ℝ) x / k) ^ 2 + k ^ 2 * ϕRe.val x ^ 2 + ϕRe.deriv x ^ 2)) +
      (∫ x in (-1 : ℝ)..1, (k ^ 2 * (-ϕIm.deriv x / k) ^ 2 +
        (-(ϕIm.deriv2Lp : ℝ → ℝ) x / k) ^ 2 + k ^ 2 * ϕIm.val x ^ 2 + ϕIm.deriv x ^ 2)) from
      (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans
        (intervalIntegral.integral_add (ii_mode_bulk k ϕRe) (ii_mode_bulk k ϕIm)),
    show ∫ x in (-1 : ℝ)..1, (((-ϕRe.deriv x / k) ^ 2 + (-ϕIm.deriv x / k) ^ 2) +
        (ϕRe.val x ^ 2 + ϕIm.val x ^ 2)) = (∫ x in (-1 : ℝ)..1, ((-ϕRe.deriv x / k) ^ 2 +
        ϕRe.val x ^ 2)) + (∫ x in (-1 : ℝ)..1, ((-ϕIm.deriv x / k) ^ 2 + ϕIm.val x ^ 2)) from
      (intervalIntegral.integral_congr fun _ _ ↦ by ring).trans
        (intervalIntegral.integral_add (iil ϕRe) (iil ϕIm))]; linarith

/-- Complex-valued horizontal Fourier mode energy inequality for a divergence-free mode
$(w_1, w_2)(x_2) \in \mathbb{C}^2$ with horizontal wavenumber $k \ne 0$. -/
theorem complex_modewise_slab_energy_le {k μ Λ : ℝ} {Ξ : ℝ × ℝ} {ϕRe ϕIm : H2ZeroSlab}
    (hk : k ≠ 0)
    (hdenRe : 0 < ∫ x in (-1 : ℝ)..1, ((ϕRe.deriv x) ^ 2 + k ^ 2 * (ϕRe.val x) ^ 2))
    (hdenIm : 0 < ∫ x in (-1 : ℝ)..1, ((ϕIm.deriv x) ^ 2 + k ^ 2 * (ϕIm.val x) ^ 2))
    (hrayRe : rayleighGrowth1D k μ Ξ ϕRe ≤ Λ) (hrayIm : rayleighGrowth1D k μ Ξ ϕIm ≤ Λ) :
    let w1 := fun x : ℝ ↦ (-(ϕRe.deriv x : ℂ) - Complex.I * (ϕIm.deriv x : ℂ)) / (Complex.I * k)
    let w1' := fun x : ℝ ↦
      (-((ϕRe.deriv2Lp : ℝ → ℝ) x : ℂ) - Complex.I * ((ϕIm.deriv2Lp : ℝ → ℝ) x : ℂ)) /
        (Complex.I * k)
    let w2 := fun x : ℝ ↦ (ϕRe.val x : ℂ) + Complex.I * (ϕIm.val x : ℂ)
    let w2' := fun x : ℝ ↦ (ϕRe.deriv x : ℂ) + Complex.I * (ϕIm.deriv x : ℂ)
    Ξ.2 * ‖w1 1‖ ^ 2 + Ξ.1 * ‖w1 (-1)‖ ^ 2 -
        μ * ∫ x in (-1 : ℝ)..1,
          (k ^ 2 * ‖w1 x‖ ^ 2 + ‖w1' x‖ ^ 2 + k ^ 2 * ‖w2 x‖ ^ 2 + ‖w2' x‖ ^ 2) ≤
      Λ * ∫ x in (-1 : ℝ)..1, (‖w1 x‖ ^ 2 + ‖w2 x‖ ^ 2) :=
  complex_modewise_slab_energy_le_aux hk (modewise_slab_energy_le hk hdenRe hrayRe)
    (modewise_slab_energy_le hk hdenIm hrayIm)

/-- Unconditional complex modewise bound for `ϕRe ϕIm : H2ZeroSlab` (allowing either or both
components to vanish) whenever `firstGrowthRate k μ Ξ ≤ Λ` and $\mu > 0$, $k \ne 0$. -/
theorem complex_modewise_slab_energy_le_of_firstGrowthRate {k μ Λ : ℝ} {Ξ : ℝ × ℝ}
    {ϕRe ϕIm : H2ZeroSlab} (hμ : 0 < μ) (hk : k ≠ 0) (hΛ : firstGrowthRate k μ Ξ ≤ Λ) :
    let w1 := fun x : ℝ ↦ (-(ϕRe.deriv x : ℂ) - Complex.I * (ϕIm.deriv x : ℂ)) / (Complex.I * k)
    let w1' := fun x : ℝ ↦
      (-((ϕRe.deriv2Lp : ℝ → ℝ) x : ℂ) - Complex.I * ((ϕIm.deriv2Lp : ℝ → ℝ) x : ℂ)) /
        (Complex.I * k)
    let w2 := fun x : ℝ ↦ (ϕRe.val x : ℂ) + Complex.I * (ϕIm.val x : ℂ)
    let w2' := fun x : ℝ ↦ (ϕRe.deriv x : ℂ) + Complex.I * (ϕIm.deriv x : ℂ)
    Ξ.2 * ‖w1 1‖ ^ 2 + Ξ.1 * ‖w1 (-1)‖ ^ 2 -
        μ * ∫ x in (-1 : ℝ)..1,
          (k ^ 2 * ‖w1 x‖ ^ 2 + ‖w1' x‖ ^ 2 + k ^ 2 * ‖w2 x‖ ^ 2 + ‖w2' x‖ ^ 2) ≤
      Λ * ∫ x in (-1 : ℝ)..1, (‖w1 x‖ ^ 2 + ‖w2 x‖ ^ 2) :=
  complex_modewise_slab_energy_le_aux hk
    (modewise_slab_energy_le_of_firstGrowthRate (ϕ := ϕRe) hμ hk hΛ)
    (modewise_slab_energy_le_of_firstGrowthRate (ϕ := ϕIm) hμ hk hΛ)

/-! ### 2D Fourier calculus, Parseval–Tonelli identity, and Proposition 4.1 -/

private lemma mkVec2_eq_pt2 : mkVec2 = NavierSlip.pt2 :=
  funext fun _ ↦ funext fun _ ↦ by rw [mkVec2_def, NavierSlip.pt2_def]
private lemma contDiff_mkVec2_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ mkVec2 p.1 p.2) :=
  mkVec2_eq_pt2 ▸ NavierSlip.contDiff_pt2_uncurry
private lemma exists_h2ZeroSlab_of_hasDerivAt_Icc {f₀ f₁ f₂ : ℝ → ℝ}
    (hd1 : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivAt f₀ (f₁ y) y)
    (hd2 : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivAt f₁ (f₂ y) y)
    (hc2 : ContinuousOn f₂ (Icc (-1 : ℝ) 1)) (hm1 : f₀ (-1) = 0) (h1 : f₀ 1 = 0) :
    ∃ ϕ : H2ZeroSlab, (∀ y ∈ Icc (-1 : ℝ) 1, ϕ.val y = f₀ y) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, ϕ.deriv y = f₁ y) ∧ (ϕ.deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] f₂ := by
  have hmem : MemLp f₂ 2 slabMeasure1D :=
    (memLp_two_iff_integrable_sq ((hc2.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo)).mpr ((hc2.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  let ϕ := H2ZeroSlab.ofDeriv2Lp (hmem.toLp f₂)
  have hae : (ϕ.deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] f₂ := by
    dsimp [ϕ]; rw [H2ZeroSlab.deriv2Lp_ofDeriv2Lp]; exact hmem.coeFn_toLp
  have hp1 : ∀ x ∈ Icc (-1 : ℝ) 1, ϕ.prim1 x = f₁ x - f₁ (-1) := fun x hx ↦ by
    have hcongr : ∫ t in (-1 : ℝ)..x, (ϕ.deriv2Lp : ℝ → ℝ) t = ∫ t in (-1 : ℝ)..x, f₂ t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae, volume.ae_ne x] with t ht hn hI
      rw [uIoc_of_le hx.1] at hI; exact ht ⟨hI.1, (lt_of_le_of_ne hI.2 hn).trans_le hx.2⟩
    rw [H2ZeroSlab.prim1_def, hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (fun t ht ↦ (hd2 t ⟨ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd2 t ⟨ht.1.le, ht.2.le.trans hx.2⟩)
      ((hc2.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
  have hc1 : ContinuousOn f₁ (Icc (-1 : ℝ) 1) :=
    fun y hy ↦ (hd2 y hy).continuousAt.continuousWithinAt
  have hp2 : ∀ x ∈ Icc (-1 : ℝ) 1, ϕ.prim2 x = f₀ x - (x + 1) * f₁ (-1) := fun x hx ↦ by
    have hii1 : IntervalIntegrable f₁ volume (-1) x :=
      (hc1.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    rw [H2ZeroSlab.prim2_def, intervalIntegral.integral_congr (g := fun s ↦ f₁ s - f₁ (-1))
        fun s hs ↦ hp1 s (by rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩),
      intervalIntegral.integral_sub hii1 intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (fun s hs ↦ (hd1 s ⟨hs.1, hs.2.trans hx.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hd1 s ⟨hs.1.le, hs.2.le.trans hx.2⟩) hii1,
      intervalIntegral.integral_const, hm1]; simp only [smul_eq_mul]; ring
  refine ⟨ϕ, fun y hy ↦ ?_, fun y hy ↦ ?_, hae⟩
  · rw [H2ZeroSlab.val_apply_of_mem hy, hp2 y hy, hp2 1 (by norm_num), h1]; ring
  · rw [H2ZeroSlab.deriv_apply_of_mem hy, hp1 y hy, hp2 1 (by norm_num), h1]; ring

private lemma fourierCoeffOn_of_periodic_hasDerivAt {L : ℝ} (hL : 0 < L)
    {f f' : ℝ → ℂ} (hper : f (2 * Real.pi * L) = f 0)
    (hf : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi * L), HasDerivAt f (f' x) x)
    (hf' : ContinuousOn f' (Icc (0 : ℝ) (2 * Real.pi * L))) (n : ℤ) :
    let hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
    fourierCoeffOn hP f' n = (Complex.I * ((n : ℝ) / L : ℂ)) * fourierCoeffOn hP f n := by
  intro hP; by_cases hn : n = 0
  · subst hn; simp only [fourierCoeffOn_eq_integral, sub_zero, neg_zero, _root_.fourier_zero,
      Int.cast_zero, zero_div, ofReal_zero, mul_zero, zero_mul, smul_eq_mul, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hf x
      (by simpa [uIcc_of_le hP.le] using hx)) (hf'.intervalIntegrable_of_Icc hP.le), hper,
      sub_self, smul_zero]
  · have hf0 := _root_.fourierCoeffOn_of_hasDerivAt hP hn
      (by simpa [uIcc_of_le hP.le] using hf) (hf'.intervalIntegrable_of_Icc hP.le)
    simp only [hper, sub_self, mul_zero, zero_sub] at hf0; rw [hf0]
    field_simp [ofReal_ne_zero.mpr Real.pi_pos.ne', ofReal_ne_zero.mpr hL.ne',
      Int.cast_ne_zero.mpr hn, Complex.I_ne_zero]; push_cast; ring

private lemma contOn_horiz_slice {g : Vec2 → ℝ}
    (hg : ContinuousOn g NavierSlip.closedChannelStrip) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1)
    (P : ℝ) : ContinuousOn (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) (Icc 0 P) :=
  Complex.continuous_ofReal.comp_continuousOn (hg.comp (contDiff_mkVec2_uncurry.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousOn
    fun _ _ ↦ NavierSlip.mem_closedChannelStrip_iff.2 (by simpa using hy))
private lemma continuousOn_horiz_int {P : ℝ} (hP : 0 ≤ P) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → Vec2 → E}
    (hF : ContinuousOn F.uncurry (Icc (0 : ℝ) P ×ˢ NavierSlip.closedChannelStrip)) :
    ContinuousOn (fun y : ℝ ↦ ∫ x₁ in (0 : ℝ)..P, F x₁ (mkVec2 x₁ y)) (Icc (-1 : ℝ) 1) := by
  let pX := Set.projIcc 0 P hP; let pY := Set.projIcc (-1 : ℝ) 1 neg_one_lt_one_slab.le
  have hpX : Continuous (fun p : ℝ × ℝ ↦ (pX p.2).1) :=
    continuous_subtype_val.comp ((continuous_projIcc (h := hP)).comp continuous_snd)
  have hpY : Continuous (fun p : ℝ × ℝ ↦ (pY p.1).1) := continuous_subtype_val.comp
    ((continuous_projIcc (h := neg_one_lt_one_slab.le)).comp continuous_fst)
  have hG : Continuous (fun y x₁ ↦ F (pX x₁).1 (mkVec2 (pX x₁).1 (pY y).1)).uncurry :=
    hF.comp_continuous (hpX.prodMk (contDiff_mkVec2_uncurry.continuous.comp (hpX.prodMk hpY)))
      fun p ↦ ⟨(pX p.2).2, NavierSlip.mem_closedChannelStrip_iff.2 (by
        simpa only [Function.comp_apply, mkVec2_apply_one] using mem_Icc.mp (pY p.1).2)⟩
  refine (continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (0 : ℝ) P)
    hG isCompact_Icc).continuousOn.congr fun y hy ↦ ?_
  rw [intervalIntegral.integral_of_le hP, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun x₁ hx₁ ↦ by
    dsimp [pX, pY]; rw [Set.projIcc_of_mem hP hx₁, Set.projIcc_of_mem neg_one_lt_one_slab.le hy]

private lemma continuousOn_fourierCoeffOn {L : ℝ} (hL : 0 < L) {g : Vec2 → ℝ}
    (hg : ContinuousOn g NavierSlip.closedChannelStrip) (n : ℤ) :
    let hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
    ContinuousOn (fun y : ℝ ↦ fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) n)
      (Icc (-1 : ℝ) 1) := by
  intro hP; refine ((continuousOn_horiz_int hP.le (F := fun (x₁ : ℝ) (z : Vec2) ↦
      _root_.fourier (-n) (x₁ : AddCircle (2 * Real.pi * L)) * (g z : ℂ))
    (((((_root_.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).comp
      continuous_fst).continuousOn.mul ((Complex.continuous_ofReal.comp_continuousOn hg).comp
        continuousOn_snd fun _ hp ↦ hp.2)))).const_mul
    ((1 / (2 * Real.pi * L) : ℝ) : ℂ)).congr fun y _ ↦ by
      simp only [fourierCoeffOn_eq_integral, sub_zero, real_smul, smul_eq_mul]
      congr 2; ext x₁; congr 1; simp only [_root_.fourier_coe_apply, sub_zero]

private lemma hasDerivAt_fourierCoeffOn_of_contDiffOn {L : ℝ} (hL : 0 < L)
    {U : Set Vec2} (hU : IsOpen U) (hstrip : NavierSlip.closedChannelStrip ⊆ U)
    {g : Vec2 → ℝ} (hg : ContDiffOn ℝ 1 g U) (n : ℤ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    let hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
    let g₂ := fun z : Vec2 ↦ fderiv ℝ g z (EuclideanSpace.single (1 : Fin 2) 1)
    HasDerivAt (fun t : ℝ ↦ fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ t) : ℂ)) n)
      (fourierCoeffOn hP (fun x₁ ↦ (g₂ (mkVec2 x₁ y) : ℂ)) n) y := by
  intro hP g₂; let P := 2 * Real.pi * L; let U' : Set (ℝ × ℝ) := {p | mkVec2 p.2 p.1 ∈ U}
  have hU' := hU.preimage (contDiff_mkVec2_uncurry.continuous.comp
    (continuous_snd.prodMk continuous_fst))
  have hsub : {y} ×ˢ Set.uIcc (0 : ℝ) P ⊆ U' := by
    rintro ⟨t, x₁⟩ ⟨ht, _⟩; rw [mem_singleton_iff] at ht; subst ht
    exact hstrip (NavierSlip.mem_closedChannelStrip_iff.2 (by simpa using hy))
  let G : ℝ × ℝ → ℂ := fun p ↦
    _root_.fourier (-n) (p.2 : AddCircle P) * Complex.ofRealCLM (g (mkVec2 p.2 p.1))
  have hfour_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ _root_.fourier (-n) (p.2 : AddCircle P)) :=
    (show (fun p : ℝ × ℝ ↦ _root_.fourier (-n) (p.2 : AddCircle P)) = fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * Complex.ofRealCLM p.2 / (P : ℂ)) from
      funext fun p ↦ by rw [_root_.fourier_coe_apply]; push_cast; rfl) ▸
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (((contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)).div_const _).of_le le_top))
  have hg_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Complex.ofRealCLM (g (mkVec2 p.2 p.1))) U' :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hg.comp ((contDiff_mkVec2_uncurry.comp
      (contDiff_snd.prodMk contDiff_fst)).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn fun _ hp ↦ hp)
  have hfderiv_eq : ∀ x₁ ∈ Set.uIcc (0 : ℝ) P, fderiv ℝ G (y, x₁) (1, 0) =
      _root_.fourier (-n) (x₁ : AddCircle P) * (g₂ (mkVec2 x₁ y) : ℂ) := fun x₁ hx₁ ↦ by
    have hmem : (y, x₁) ∈ U' := hsub ⟨mem_singleton y, hx₁⟩
    have hpair : HasDerivAt (fun t : ℝ ↦ (t, x₁)) (1, 0) y := by
      simpa using ((hasDerivAt_id' y).hasFDerivAt.prodMk
        (hasDerivAt_const y x₁).hasFDerivAt).hasDerivAt
    have hdg : HasDerivAt (fun t ↦ g (mkVec2 x₁ t)) (g₂ (mkVec2 x₁ y)) y :=
      ((hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hmem)).hasFDerivAt
        |>.comp_hasDerivAt y (mkVec2_eq_pt2 ▸ NavierSlip.hasDerivAt_pt2_right x₁ y)
    exact ((((hfour_cd.contDiffOn.mul hg_cd).differentiableOn one_ne_zero).differentiableAt
      (hU'.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt y hpair).unique (by
      simpa only [Function.comp_def, G, Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hdg).const_mul
          (_root_.fourier (-n) (x₁ : AddCircle P))))
  have hhd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU'
    (hfour_cd.contDiffOn.mul hg_cd) hsub).2.const_mul ((1 / P : ℝ) : ℂ)
  rw [intervalIntegral.integral_congr hfderiv_eq] at hhd
  refine (hhd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_ <;>
    · dsimp [P, G]; rw [fourierCoeffOn_eq_integral]; simp [sub_zero, real_smul, smul_eq_mul]

private lemma parseval_horiz_slice {L : ℝ} (hL : 0 < L) {g : Vec2 → ℝ}
    (hg : ContinuousOn g NavierSlip.closedChannelStrip) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    let hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
    Summable (fun n : ℤ ↦ ‖fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) n‖ ^ 2) ∧
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (g (mkVec2 x₁ y)) ^ 2 =
      (2 * Real.pi * L) * ∑' n : ℤ,
        ‖fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) n‖ ^ 2 := by
  intro hP; let P := 2 * Real.pi * L; let fy : ℝ → ℂ := fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)
  have hfy_cont := contOn_horiz_slice hg hy P
  have hfy_L2 : MemLp fy 2 (volume.restrict (Ioc 0 P)) :=
    (memLp_two_iff_integrable_sq_norm
      ((hfy_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((hfy_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  refine ⟨(hasSum_sq_fourierCoeffOn hP hfy_L2).summable, ?_⟩
  have h := congrArg (P * ·) (tsum_sq_fourierCoeffOn hP hfy_L2).symm
  simp only [P, fy, sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rwa [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul] at h

private lemma parseval_channelStrip {L : ℝ} (hL : 0 < L) {g : Vec2 → ℝ}
    (hg : ContinuousOn g NavierSlip.closedChannelStrip) :
    let hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
    Summable (fun n : ℤ ↦ ∫ y in (-1 : ℝ)..1,
      ‖fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) n‖ ^ 2) ∧
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1, (g (mkVec2 x₁ y)) ^ 2 =
      (2 * Real.pi * L) * ∑' n : ℤ, ∫ y in (-1 : ℝ)..1,
        ‖fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) n‖ ^ 2 := by
  intro hP; let P := 2 * Real.pi * L
  let hHat : ℤ → ℝ → ℝ := fun n y ↦ ‖fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) n‖ ^ 2
  have hHat_nn : ∀ n y, 0 ≤ hHat n y := fun _ _ ↦ sq_nonneg _
  have hHat_int n : Integrable (hHat n) slabMeasure1D := (((continuousOn_fourierCoeffOn hL hg
    n).norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  let rhs : ℝ → ℝ := fun y ↦ P⁻¹ * ∫ x₁ in (0 : ℝ)..P, (g (mkVec2 x₁ y)) ^ 2
  have hg2 : ContinuousOn (fun z ↦ g z ^ 2) NavierSlip.closedChannelStrip := hg.pow 2
  have hrhs_int : Integrable rhs slabMeasure1D := ((continuous_const.continuousOn.mul
    (continuousOn_horiz_int hP.le (F := fun _ z ↦ g z ^ 2) (hg2.comp continuousOn_snd
      fun _ hp ↦ hp.2))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hae_rhs : ∀ y ∈ Icc (-1 : ℝ) 1, ∑' n : ℤ, hHat n y = rhs y := fun y hy ↦ by
    have h := congrArg (P⁻¹ * ·) (parseval_horiz_slice hL hg hy).2.symm
    rwa [← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul] at h
  have htsum_ne_top : (∑' n : ℤ, ∫⁻ y, ‖hHat n y‖ₑ ∂slabMeasure1D) ≠ (⊤ : ℝ≥0∞) := by
    simp_rw [Real.eNorm_of_nonneg (hHat_nn _ _)]
    rw [← MeasureTheory.lintegral_tsum (f := fun n y ↦ ENNReal.ofReal (hHat n y)) fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hHat_int n).aestronglyMeasurable.aemeasurable,
      lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (hHat_nn · y)
          (parseval_horiz_slice hL hg (Ioo_subset_Icc_self hy)).1,
          hae_rhs y (Ioo_subset_Icc_self hy)]),
      ← ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall fun _ ↦ mul_nonneg
        (inv_nonneg.mpr hP.le) (intervalIntegral.integral_nonneg hP.le fun _ _ ↦ sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · have h_enn : ∀ n : ℤ, ∫⁻ y, ‖hHat n y‖ₑ ∂slabMeasure1D =
        ((Real.toNNReal (∫ y in (-1 : ℝ)..1, hHat n y) : NNReal) : ℝ≥0∞) := fun n ↦ by
      simp_rw [Real.eNorm_of_nonneg (hHat_nn _ _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hHat_int n) (Eventually.of_forall (hHat_nn n)),
        intervalIntegral.integral_of_le neg_one_lt_one_slab.le, integral_Ioc_eq_integral_Ioo,
        ENNReal.ofReal]
    simp_rw [h_enn] at htsum_ne_top
    exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_ne_top)).congr
      fun n ↦ Real.coe_toNNReal _ (intervalIntegral.integral_nonneg neg_one_lt_one_slab.le
        fun y _ ↦ hHat_nn n y)
  · have hfub := NavierSlip.setIntegral_channelSlice_eq_iterated (c := 0) (d := P) hP.le
      (g := fun z : Vec2 ↦ (g z) ^ 2)
      (NavierSlip.integrableOn_periodicCell_of_continuousOn L hg2)
    have h_int := (MeasureTheory.integral_tsum (fun n ↦ (hHat_int n).aestronglyMeasurable)
      htsum_ne_top).trans (tsum_congr fun n ↦ ((intervalIntegral.integral_of_le
      neg_one_lt_one_slab.le).trans integral_Ioc_eq_integral_Ioo).symm)
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
      hae_rhs y (Ioo_subset_Icc_self hy)), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le neg_one_lt_one_slab.le,
      intervalIntegral.integral_const_mul, mkVec2_eq_pt2, ← hfub.2, hfub.1,
      ← mkVec2_eq_pt2] at h_int
    have hmul := congrArg (P * ·) h_int.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul, eq_comm] at hmul

private lemma iterated_sum_fin2 {L : ℝ} (hL : 0 < L) {f : Fin 2 → Vec2 → ℝ}
    (hf : ∀ i, ContinuousOn (f i) NavierSlip.closedChannelStrip) :
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, ∑ i : Fin 2, f i (mkVec2 x₁ x₂) =
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, f 0 (mkVec2 x₁ x₂)) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, f 1 (mkVec2 x₁ x₂)) := by
  have hii := fun i ↦ NavierSlip.intervalIntegrable_iterated_of_continuousOn hL.le (hf i)
  simp only [← mkVec2_eq_pt2] at hii
  rw [intervalIntegral.integral_congr fun x₁ hx₁ ↦ (intervalIntegral.integral_congr fun _ _ ↦ by
      simp [Fin.sum_univ_two]).trans (intervalIntegral.integral_add ((hii 0).1 x₁ hx₁)
      ((hii 1).1 x₁ hx₁)), intervalIntegral.integral_add (hii 0).2 (hii 1).2]

/-- **Proposition 4.1** (`\label{PropSharpGrowthRate}`, Eq. `\eqref{eq:4.27}`,
`Navier-revision.tex`, lines 593–600, `arXiv:2512.23946v2`): for any $C^2$ horizontally
$2\pi L$-periodic divergence-free velocity field $\mathbf{w} = (w_1, w_2)$ on
$\mathbb{R} \times [-1, 1]$ satisfying impermeability $w_2(x_1, \pm 1) = 0$ and
`NavierSlip.HasZeroHorizMean L w`, if $\lambda_1(n / L) \le \Lambda$ for all
$n \in \mathbb{Z} \setminus \{0\}$, then
$$-\mu \int_0^{2\pi L}\!\int_{-1}^1 |\nabla \mathbf{w}|^2\,dx_2\,dx_1 +
\xi_+ \int_0^{2\pi L} w_1(x_1, 1)^2\,dx_1 + \xi_- \int_0^{2\pi L} w_1(x_1, -1)^2\,dx_1
\le \Lambda \int_0^{2\pi L}\!\int_{-1}^1 |\mathbf{w}|^2\,dx_2\,dx_1.$$ -/
theorem propSharpGrowthRate {L μ Λ : ℝ} {Ξ : ℝ × ℝ} {U : Set Vec2} {w : Vec2 → Vec2}
    (hL : 0 < L) (hμ : 0 < μ) (hU : IsOpen U) (hstrip : NavierSlip.closedChannelStrip ⊆ U)
    (hw : ContDiffOn ℝ 2 w U)
    (hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn slabStrip w)
    (hw_per : IsHorizontallyPeriodic L w)
    (hw_bdry : ∀ x₁ : ℝ, w (mkVec2 x₁ 1) 1 = 0 ∧ w (mkVec2 x₁ (-1)) 1 = 0)
    (hw_mean : NavierSlip.HasZeroHorizMean L w)
    (hΛ : ∀ n : ℤ, n ≠ 0 → firstGrowthRate ((n : ℝ) / L) μ Ξ ≤ Λ) :
    -μ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2,
          ((fderiv ℝ w (mkVec2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2) +
      Ξ.2 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ 1) 0) ^ 2) +
      Ξ.1 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ (-1)) 0) ^ 2) ≤
      Λ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ‖w (mkVec2 x₁ x₂)‖ ^ 2) := by
  have hP : 0 < 2 * Real.pi * L := by positivity
  let P := 2 * Real.pi * L; let wComp : Fin 2 → Vec2 → ℝ := fun i z ↦ w z i
  let dw : Fin 2 → Fin 2 → Vec2 → ℝ := fun i j z ↦ (fderiv ℝ w z (EuclideanSpace.single j 1)) i
  let d2w2 : Vec2 → ℝ := fun z ↦ fderiv ℝ (dw 1 1) z (EuclideanSpace.single 1 1)
  have hwC : ∀ i, ContDiffOn ℝ 2 (wComp i) U :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hw
  have hdwC i j : ContDiffOn ℝ 1 (dw i j) U := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    |>.comp_contDiffOn ((hw.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const)
  have hd2c : ContinuousOn d2w2 NavierSlip.closedChannelStrip :=
    (((hdwC 1 1).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const).mono hstrip
  have hwc := fun i ↦ (hwC i).continuousOn.mono hstrip
  have hdwc := fun i j ↦ (hdwC i j).continuousOn.mono hstrip
  have hfderiv_comp : ∀ (i j : Fin 2) (z : Vec2), z ∈ U → fderiv ℝ (wComp i) z
      (EuclideanSpace.single j 1) = dw i j z := fun i j z hz ↦ congrArg (· (EuclideanSpace.single
    j 1)) ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z ((hw.differentiableOn (by decide :
    (2 : WithTop ℕ∞) ≠ 0)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt).fderiv
  have hdiv_strip : ∀ z ∈ NavierSlip.closedChannelStrip, dw 0 0 z + dw 1 1 z = 0 := fun z hz ↦ by
    rw [← mkVec2_eta z]
    exact EqOn.of_subset_closure (fun y hy ↦ by
      have hpt := hdiv.pointwiseDiv_eq_zero (x := mkVec2 (z 0) y) (mem_slabStrip_iff.2 (by simpa))
      rw [TauCeti.PDE.pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis] at hpt
      simpa [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply, dw] using hpt)
      (((hdwc 0 0).add (hdwc 1 1)).comp (contDiff_mkVec2_uncurry.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun _ hy ↦
          NavierSlip.mem_closedChannelStrip_iff.2 (by simpa using hy)) continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
      (NavierSlip.mem_closedChannelStrip_iff.mp hz)
  let ch (g : Vec2 → ℝ) (n : ℤ) (y : ℝ) := fourierCoeffOn hP (fun x₁ ↦ (g (mkVec2 x₁ y) : ℂ)) n
  let c₁ := ch (wComp 0); let c₂ := ch (wComp 1); let dc₁ := ch (dw 0 1)
  let dc₂ := ch (dw 1 1); let d2c₂ := ch d2w2; let dx1_w := fun i ↦ ch (dw i 0)
  have hdx1_w : ∀ (i : Fin 2) (n : ℤ) (y : ℝ), y ∈ Icc (-1 : ℝ) 1 →
      dx1_w i n y = (Complex.I * ((n : ℝ) / L : ℂ)) * ch (wComp i) n y := fun i n y hy ↦
    fourierCoeffOn_of_periodic_hasDerivAt hL (congrArg (fun v : Vec2 ↦ (v i : ℂ))
      (by simpa using isHorizontallyPeriodic_iff.1 hw_per 0 y)) (fun x₁ _ ↦
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x₁ (mkVec2_eq_pt2 ▸
        NavierSlip.hasDerivAt_coord_pt2_left hU hstrip (hw.of_le one_le_two) i x₁ y hy))
      (contOn_horiz_slice (hdwc i 0) hy P) n
  have hdiv_mode : ∀ (n : ℤ) (y : ℝ), y ∈ Icc (-1 : ℝ) 1 →
      (Complex.I * ((n : ℝ) / L : ℂ)) * c₁ n y + dc₂ n y = 0 := fun n y hy ↦ by
    rw [← hdx1_w 0 n y hy]; dsimp [dx1_w, dc₂, ch]
    have hc : ∀ j : Fin 2, ContinuousOn (fun x₁ : ℝ ↦ _root_.fourier (-n)
        (x₁ : AddCircle (2 * Real.pi * L - 0)) * (dw j j (mkVec2 x₁ y) : ℂ)) (Icc 0 P) := fun j ↦
      (((_root_.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn).mul
        (contOn_horiz_slice (hdwc j j) hy P)
    simp only [fourierCoeffOn_eq_integral, sub_zero, real_smul, smul_eq_mul, ← mul_add]
    rw [← intervalIntegral.integral_add ((hc 0).intervalIntegrable_of_Icc hP.le)
      ((hc 1).intervalIntegrable_of_Icc hP.le), (intervalIntegral.integral_congr fun x₁ _ ↦ by
        rw [← mul_add, ← Complex.ofReal_add, hdiv_strip (mkVec2 x₁ y)
          (NavierSlip.mem_closedChannelStrip_iff.2 (by simpa using hy)),
          Complex.ofReal_zero, mul_zero]).trans intervalIntegral.integral_zero, mul_zero]
  have hdc_at : ∀ (i : Fin 2) (n : ℤ) (y : ℝ), y ∈ Icc (-1 : ℝ) 1 →
      HasDerivAt (ch (wComp i) n) (ch (dw i 1) n y) y := fun i n y hy ↦
    (hasDerivAt_fourierCoeffOn_of_contDiffOn hL hU hstrip ((hwC i).of_le one_le_two) n hy
      |>.congr_deriv (congrArg (fourierCoeffOn hP · n) (funext fun x₁ ↦ congrArg _
        (hfderiv_comp i 1 _ (hstrip (NavierSlip.mem_closedChannelStrip_iff.2
          (by simpa using hy)))))))
  have hd2c₂_at : ∀ n y, y ∈ Icc (-1 : ℝ) 1 → HasDerivAt (dc₂ n) (d2c₂ n y) y :=
    fun n y hy ↦ hasDerivAt_fourierCoeffOn_of_contDiffOn hL hU hstrip (hdwC 1 1) n hy
  have hc₂_bdry : ∀ n : ℤ, c₂ n (-1) = 0 ∧ c₂ n 1 = 0 := fun n ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [c₂, ch, wComp, fourierCoeffOn_eq_integral, sub_zero, real_smul,
      smul_eq_mul] <;> rw [(intervalIntegral.integral_congr fun x₁ _ ↦ by
        simp [(hw_bdry x₁).1, (hw_bdry x₁).2]).trans intervalIntegral.integral_zero, mul_zero]
  have hc₁_zero : ∀ y ∈ Icc (-1 : ℝ) 1, c₁ 0 y = 0 := fun y hy ↦ by
    have hm := NavierSlip.hasZeroHorizMean_iff.1 hw_mean y hy; rw [← mkVec2_eq_pt2] at hm
    simp only [c₁, ch, wComp, fourierCoeffOn_eq_integral, sub_zero, neg_zero, _root_.fourier_zero,
      real_smul, smul_eq_mul, one_mul, intervalIntegral.integral_ofReal, hm, ofReal_zero,
      mul_zero]
  have hdc₁_zero y (hy : y ∈ Ioo (-1 : ℝ) 1) : dc₁ 0 y = 0 := ((hdc_at 0 0 y
    (Ioo_subset_Icc_self hy)).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo (-1 : ℝ) 1, Ioo_mem_nhds hy.1 hy.2, fun t ht ↦ (hc₁_zero t
        (Ioo_subset_Icc_self ht)).symm⟩)).unique (hasDerivAt_const y (0 : ℂ))
  have hc₂_zero : ∀ y ∈ Icc (-1 : ℝ) 1, c₂ 0 y = 0 := fun y hy ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      (fun t ht ↦ (hdc_at 1 0 t ⟨ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdc_at 1 0 t ⟨ht.1.le, ht.2.le.trans hy.2⟩) (((continuousOn_fourierCoeffOn
        hL (hdwc 1 1) 0).mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
    rw [(intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hy.1] at ht; simpa using hdiv_mode 0 t ⟨ht.1, ht.2.trans hy.2⟩).trans
      intervalIntegral.integral_zero] at hint
    exact (sub_eq_zero.mp hint.symm).trans (hc₂_bdry 0).1
  have hmode_le : ∀ n : ℤ,
      Ξ.2 * ‖c₁ n 1‖ ^ 2 + Ξ.1 * ‖c₁ n (-1)‖ ^ 2 -
          μ * ((∫ y in (-1 : ℝ)..1, ‖dx1_w 0 n y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖dc₁ n y‖ ^ 2) +
            (∫ y in (-1 : ℝ)..1, ‖dx1_w 1 n y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖dc₂ n y‖ ^ 2)) ≤
        Λ * ((∫ y in (-1 : ℝ)..1, ‖c₁ n y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖c₂ n y‖ ^ 2)) := by
    intro n; by_cases hn : n = 0
    · subst hn
      have hz : ∀ (f : ℝ → ℂ), (∀ y ∈ Ioo (-1 : ℝ) 1, f y = 0) →
          ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 = 0 := fun f hf ↦ by
        rw [intervalIntegral.integral_of_le neg_one_lt_one_slab.le, integral_Ioc_eq_integral_Ioo]
        exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
          fun y hy ↦ by simp [hf y hy])
      have hI : Ioo (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self
      rw [hc₁_zero 1 (by norm_num), hc₁_zero (-1) (by norm_num),
        hz _ (fun y hy ↦ by rw [hdx1_w 0 0 y (hI hy)]; simp), hz _ hdc₁_zero,
        hz _ (fun y hy ↦ by rw [hdx1_w 1 0 y (hI hy)]; simp),
        hz _ (fun y hy ↦ by simpa using hdiv_mode 0 y (hI hy)),
        hz _ (fun y hy ↦ hc₁_zero y (hI hy)), hz _ (fun y hy ↦ hc₂_zero y (hI hy))]; simp
    · set k : ℝ := (n : ℝ) / L; have hk : k ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hn) hL.ne'
      have hkC : ((n : ℝ) / L : ℂ) = (k : ℂ) := by dsimp [k]; push_cast; rfl
      have mkSlab (T : ℂ →L[ℝ] ℝ) (h0 : T 0 = 0) := exists_h2ZeroSlab_of_hasDerivAt_Icc
        (fun y hy ↦ T.hasFDerivAt.comp_hasDerivAt y (hdc_at 1 n y hy))
        (fun y hy ↦ T.hasFDerivAt.comp_hasDerivAt y (hd2c₂_at n y hy))
        (T.continuous.comp_continuousOn (continuousOn_fourierCoeffOn hL hd2c n))
        ((congrArg T (hc₂_bdry n).1).trans h0) ((congrArg T (hc₂_bdry n).2).trans h0)
      obtain ⟨ϕRe, hRe_val, hRe_der, hRe_d2⟩ := mkSlab Complex.reCLM rfl
      obtain ⟨ϕIm, hIm_val, hIm_der, hIm_d2⟩ := mkSlab Complex.imCLM rfl
      have hIk : (Complex.I * (k : ℂ)) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hk)
      let u1 := fun x ↦ (-(ϕRe.deriv x : ℂ) - Complex.I * (ϕIm.deriv x : ℂ)) / (Complex.I * k)
      let u1' := fun x ↦ (-((ϕRe.deriv2Lp : ℝ → ℝ) x : ℂ) -
        Complex.I * ((ϕIm.deriv2Lp : ℝ → ℝ) x : ℂ)) / (Complex.I * k)
      let u2 := fun x ↦ (ϕRe.val x : ℂ) + Complex.I * (ϕIm.val x : ℂ)
      let u2' := fun x ↦ (ϕRe.deriv x : ℂ) + Complex.I * (ϕIm.deriv x : ℂ)
      have hc₂_eq : ∀ y ∈ Icc (-1 : ℝ) 1, c₂ n y = u2 y := fun y hy ↦ Complex.ext
        (by simpa [u2] using (hRe_val y hy).symm) (by simpa [u2] using (hIm_val y hy).symm)
      have hdc₂_eq : ∀ y ∈ Icc (-1 : ℝ) 1, dc₂ n y = u2' y := fun y hy ↦ Complex.ext
        (by simpa [u2'] using (hRe_der y hy).symm) (by simpa [u2'] using (hIm_der y hy).symm)
      have hc₁_eq : ∀ y ∈ Icc (-1 : ℝ) 1, c₁ n y = u1 y := fun y hy ↦ eq_div_of_mul_eq hIk (by
        have h0 := hdiv_mode n y hy; rw [hdc₂_eq y hy, hkC] at h0; linear_combination h0)
      have hdc₁_ae : (fun y ↦ ‖dc₁ n y‖ ^ 2) =ᵐ[slabMeasure1D] fun y ↦ ‖u1' y‖ ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hRe_d2, hIm_d2] with y hy hre him
        have hd_zero := ((((hdc_at 0 n y (Ioo_subset_Icc_self hy)).const_mul
          (Complex.I * k)).add (hd2c₂_at n y (Ioo_subset_Icc_self hy))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
            have ht' := hdiv_mode n t (Ioo_subset_Icc_self ht); rw [hkC] at ht'
            exact ht'.symm)).unique (hasDerivAt_const y (0 : ℂ))
        rw [show dc₁ n y = u1' y from eq_div_of_mul_eq hIk (by
          dsimp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
          have hri := (Complex.re_add_im (d2c₂ n y)).symm; rw [← hre, ← him] at hri
          linear_combination hd_zero - hri)]
      have hmode := complex_modewise_slab_energy_le_of_firstGrowthRate
        (ϕRe := ϕRe) (ϕIm := ϕIm) hμ hk (hΛ n hn)
      change Ξ.2 * ‖u1 1‖ ^ 2 + Ξ.1 * ‖u1 (-1)‖ ^ 2 - μ * ∫ x in (-1 : ℝ)..1,
          (k ^ 2 * ‖u1 x‖ ^ 2 + ‖u1' x‖ ^ 2 + k ^ 2 * ‖u2 x‖ ^ 2 + ‖u2' x‖ ^ 2) ≤
        Λ * ∫ x in (-1 : ℝ)..1, (‖u1 x‖ ^ 2 + ‖u2 x‖ ^ 2) at hmode
      have hI g (hg : ContinuousOn g NavierSlip.closedChannelStrip) :
          IntervalIntegrable (fun y ↦ ‖ch g n y‖ ^ 2) volume (-1) 1 :=
        ((continuousOn_fourierCoeffOn hL hg n).norm.pow 2).intervalIntegrable_of_Icc
          neg_one_lt_one_slab.le
      have hadd a b := hI _ (hdwc a b)
      have hint_bulk_eq : ∫ x in (-1 : ℝ)..1, (k ^ 2 * ‖u1 x‖ ^ 2 + ‖u1' x‖ ^ 2 +
            k ^ 2 * ‖u2 x‖ ^ 2 + ‖u2' x‖ ^ 2) = (∫ y in (-1 : ℝ)..1, ‖dx1_w 0 n y‖ ^ 2) +
          (∫ y in (-1 : ℝ)..1, ‖dc₁ n y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖dx1_w 1 n y‖ ^ 2) +
          (∫ y in (-1 : ℝ)..1, ‖dc₂ n y‖ ^ 2) := by
        rw [← intervalIntegral.integral_add (hadd 0 0) (hadd 0 1),
          ← intervalIntegral.integral_add ((hadd 0 0).add (hadd 0 1)) (hadd 1 0),
          ← intervalIntegral.integral_add (((hadd 0 0).add (hadd 0 1)).add (hadd 1 0)) (hadd 1 1)]
        simp_rw [intervalIntegral.integral_of_le neg_one_lt_one_slab.le,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hdc₁_ae] with y hy hy_dc1
        have hyI := Ioo_subset_Icc_self hy
        have hsc (f g : ℂ) (h : g = Complex.I * k * f) : k ^ 2 * ‖f‖ ^ 2 = ‖g‖ ^ 2 := by
          subst h; simp [mul_pow, sq_abs]
        rw [hsc _ (dx1_w 0 n y) (by rw [← hc₁_eq y hyI, hdx1_w 0 n y hyI, hkC]), ← hy_dc1,
          hsc _ (dx1_w 1 n y) (by rw [← hc₂_eq y hyI, hdx1_w 1 n y hyI, hkC]), ← hdc₂_eq y hyI]
      have hint_l2_eq : ∫ x in (-1 : ℝ)..1, (‖u1 x‖ ^ 2 + ‖u2 x‖ ^ 2) =
          (∫ y in (-1 : ℝ)..1, ‖c₁ n y‖ ^ 2) + (∫ y in (-1 : ℝ)..1, ‖c₂ n y‖ ^ 2) :=
        (intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le neg_one_lt_one_slab.le] at hy; rw [← hc₁_eq y hy, ← hc₂_eq y hy]).trans
          (intervalIntegral.integral_add (hI _ (hwc 0)) (hI _ (hwc 1)))
      rwa [← hc₁_eq 1 (by norm_num), ← hc₁_eq (-1) (by norm_num), hint_bulk_eq, hint_l2_eq]
        at hmode
  have hPc := fun i ↦ parseval_channelStrip hL (hwc i)
  have hPd := fun i j ↦ parseval_channelStrip hL (hdwc i j)
  have hPs := fun (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) ↦ parseval_horiz_slice hL (hwc 0) hy
  have sT := (hPs 1 (by norm_num)).1; have sB := (hPs (-1) (by norm_num)).1
  have sd := fun i j ↦ (hPd i j).1; have sc := fun i ↦ (hPc i).1
  have hsumB := (sT.mul_left Ξ.2).add (sB.mul_left Ξ.1)
  have hsumD := ((((sd 0 0).add (sd 0 1)).add (sd 1 0)).add (sd 1 1)).mul_left μ
  have htsum_le :=
    Summable.tsum_le_tsum hmode_le (hsumB.sub hsumD) (((sc 0).add (sc 1)).mul_left Λ)
  rw [Summable.tsum_sub hsumB hsumD, Summable.tsum_add (sT.mul_left Ξ.2) (sB.mul_left Ξ.1),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    Summable.tsum_add (((sd 0 0).add (sd 0 1)).add (sd 1 0)) (sd 1 1),
    Summable.tsum_add ((sd 0 0).add (sd 0 1)) (sd 1 0), Summable.tsum_add (sd 0 0) (sd 0 1),
    tsum_mul_left, Summable.tsum_add (sc 0) (sc 1)] at htsum_le
  have hmul := mul_le_mul_of_nonneg_left htsum_le hP.le
  have hgrad := iterated_sum_fin2 hL (f := fun i z ↦ ∑ j : Fin 2, (dw i j z) ^ 2) fun i ↦ by
    simp only [Fin.sum_univ_two]; exact ((hdwc i 0).pow 2).add ((hdwc i 1).pow 2)
  rw [iterated_sum_fin2 hL (f := fun j z ↦ (dw 0 j z) ^ 2) fun j ↦ (hdwc 0 j).pow 2,
    iterated_sum_fin2 hL (f := fun j z ↦ (dw 1 j z) ^ 2) fun j ↦ (hdwc 1 j).pow 2] at hgrad
  have hl2 := iterated_sum_fin2 hL (f := fun i z ↦ (wComp i z) ^ 2) fun i ↦ (hwc i).pow 2
  have hl2_norm : ∀ x₁ x₂, ‖w (mkVec2 x₁ x₂)‖ ^ 2 = ∑ i : Fin 2, (wComp i (mkVec2 x₁ x₂)) ^ 2 :=
    fun _ _ ↦ by simp [EuclideanSpace.norm_sq_eq, wComp, Real.norm_eq_abs, sq_abs]
  simp_rw [← hl2_norm] at hl2
  dsimp only [wComp, dw] at hPs hPc hPd hgrad hl2
  simp only [mul_sub, mul_add, mul_left_comm (2 * Real.pi * L)] at hmul
  rw [hgrad, hl2, (hPs 1 (by norm_num)).2, (hPs (-1) (by norm_num)).2, (hPd 0 0).2, (hPd 0 1).2,
    (hPd 1 0).2, (hPd 1 1).2, (hPc 0).2, (hPc 1).2]; linarith

/-- Specialization of `propSharpGrowthRate` at `Λ = maxGrowthRate L μ Ξ`. -/
theorem propSharpGrowthRate_maxGrowthRate {L μ : ℝ} {Ξ : ℝ × ℝ} {U : Set Vec2} {w : Vec2 → Vec2}
    (hL : 0 < L) (hμ : 0 < μ) (hU : IsOpen U) (hstrip : NavierSlip.closedChannelStrip ⊆ U)
    (hw : ContDiffOn ℝ 2 w U)
    (hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn slabStrip w)
    (hw_per : IsHorizontallyPeriodic L w)
    (hw_bdry : ∀ x₁ : ℝ, w (mkVec2 x₁ 1) 1 = 0 ∧ w (mkVec2 x₁ (-1)) 1 = 0)
    (hw_mean : NavierSlip.HasZeroHorizMean L w) :
    -μ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2,
          ((fderiv ℝ w (mkVec2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2) +
      Ξ.2 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ 1) 0) ^ 2) +
      Ξ.1 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ (-1)) 0) ^ 2) ≤
      maxGrowthRate L μ Ξ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ‖w (mkVec2 x₁ x₂)‖ ^ 2) :=
  propSharpGrowthRate hL hμ hU hstrip hw hdiv hw_per hw_bdry hw_mean
    fun _ hn ↦ firstGrowthRate_le_maxGrowthRate hμ hn

/-- Pointwise operator-norm-squared bound by the Frobenius norm squared of `fderiv ℝ w z`. -/
theorem norm_fderiv_sq_le_frobenius (T : Vec2 →L[ℝ] Vec2) :
    ‖T‖ ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ((T (EuclideanSpace.single j 1)) i) ^ 2 := by
  set S := ∑ i : Fin 2, ∑ j : Fin 2, ((T (EuclideanSpace.single j 1)) i) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Real.sq_sqrt hS ▸ (sq_le_sq₀ (norm_nonneg T) (Real.sqrt_nonneg S)).2
    (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun v ↦ le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hc : ∀ i : Fin 2, T v i = v 0 * (T (EuclideanSpace.single 0 1)) i +
          v 1 * (T (EuclideanSpace.single 1 1)) i := fun i ↦ by
        conv_lhs => rw [show v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
          v 1 • EuclideanSpace.single (1 : Fin 2) 1 by ext j; fin_cases j <;> simp]
        simp [map_add, map_smul, smul_eq_mul]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hc 0, hc 1, S]
      nlinarith [sq_nonneg (v 0 * (T (EuclideanSpace.single 1 1)) 0 -
        v 1 * (T (EuclideanSpace.single 0 1)) 0), sq_nonneg (v 0 *
        (T (EuclideanSpace.single 1 1)) 1 - v 1 * (T (EuclideanSpace.single 0 1)) 1)])
      (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)))

/-- Period-cell formulation of Proposition 4.1 (`\label{PropSharpGrowthRate}`,
Eq. `\eqref{eq:4.27}`, `Navier-revision.tex`, lines 593–600) using `NavierSlip.periodicCell L`
and `NavierSlip.cellL2NormSq L w`. -/
theorem propSharpGrowthRate_periodicCell {L μ Λ : ℝ} {Ξ : ℝ × ℝ} {U : Set Vec2} {w : Vec2 → Vec2}
    (hL : 0 < L) (hμ : 0 < μ) (hU : IsOpen U) (hstrip : NavierSlip.closedChannelStrip ⊆ U)
    (hw : ContDiffOn ℝ 2 w U)
    (hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn slabStrip w)
    (hw_per : IsHorizontallyPeriodic L w)
    (hw_bdry : ∀ x₁ : ℝ, w (mkVec2 x₁ 1) 1 = 0 ∧ w (mkVec2 x₁ (-1)) 1 = 0)
    (hw_mean : NavierSlip.HasZeroHorizMean L w)
    (hΛ : ∀ n : ℤ, n ≠ 0 → firstGrowthRate ((n : ℝ) / L) μ Ξ ≤ Λ) :
    -μ * (∫ x in (NavierSlip.periodicCell L : Set Vec2),
        ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w x (EuclideanSpace.single j 1)) i) ^ 2) +
      Ξ.2 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ 1) 0) ^ 2) +
      Ξ.1 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ (-1)) 0) ^ 2) ≤
      Λ * NavierSlip.cellL2NormSq L w := by
  have hcomp (i j : Fin 2) : ContinuousOn (fun x : Vec2 ↦
      ((fderiv ℝ w x (EuclideanSpace.single j 1)) i) ^ 2) NavierSlip.closedChannelStrip :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (((hw.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.mono
        hstrip).clm_apply continuousOn_const)).pow 2
  have hfg : ContinuousOn (fun x : Vec2 ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      ((fderiv ℝ w x (EuclideanSpace.single j 1)) i) ^ 2) NavierSlip.closedChannelStrip := by
    simp only [Fin.sum_univ_two]
    exact ((hcomp 0 0).add (hcomp 0 1)).add ((hcomp 1 0).add (hcomp 1 1))
  rw [(NavierSlip.setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
    (by positivity) (NavierSlip.integrableOn_periodicCell_of_continuousOn L hfg)).1,
    ← mkVec2_eq_pt2, NavierSlip.cellL2NormSq_apply, ← mkVec2_eq_pt2]
  exact propSharpGrowthRate hL hμ hU hstrip hw hdiv hw_per hw_bdry hw_mean hΛ

/-- Explicit counterexample showing why Proposition 4.1 (`\label{PropSharpGrowthRate}`,
Eq. `\eqref{eq:4.27}`, `Navier-revision.tex`, lines 593–600, `arXiv:2512.23946v2`) omits
and requires the horizontal zero-mean condition
$\int_{2\pi L \mathbb{T}} w_1(x_1, x_2)\,dx_1 = 0$: for the constant horizontal shear flow
$\mathbf{w}(x_1, x_2) = (1, 0)$ on $(0, 2\pi L) \times (-1, 1)$ ($L > 0$), whenever
$2\Lambda < \xi_+ + \xi_-$, the boundary-slip energy $2\pi L(\xi_+ + \xi_-)$ strictly exceeds
$\Lambda \int_\Omega |\mathbf{w}|^2\,dx = 4\pi L \Lambda$. -/
theorem counterexample_constant_shear_growth_rate {L μ Λ : ℝ} {Ξ : ℝ × ℝ}
    (hL : 0 < L) (hgap : 2 * Λ < Ξ.1 + Ξ.2) :
    let w : Vec2 → Vec2 := fun _ ↦ mkVec2 1 0
    ContDiff ℝ (⊤ : WithTop ℕ∞) w ∧
    TauCeti.PDE.IsClassicalDivergenceFreeOn slabStrip w ∧
    IsHorizontallyPeriodic L w ∧
    (∀ x₁ : ℝ, w (mkVec2 x₁ 1) 1 = 0 ∧ w (mkVec2 x₁ (-1)) 1 = 0) ∧
    Λ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, ‖w (mkVec2 x₁ x₂)‖ ^ 2) <
      -μ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ‖fderiv ℝ w (mkVec2 x₁ x₂)‖ ^ 2) +
        Ξ.2 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ 1) 0) ^ 2) +
        Ξ.1 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (mkVec2 x₁ (-1)) 0) ^ 2) := by
  dsimp only; refine ⟨contDiff_const, TauCeti.PDE.isClassicalDivergenceFreeOn_const _ _,
    isHorizontallyPeriodic_const L (mkVec2 1 0), fun _ ↦ ⟨by simp, by simp⟩, ?_⟩
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mkVec2_apply_zero, mkVec2_apply_one,
    Real.norm_eq_abs, sq_abs, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, fderiv_const_apply, norm_zero, intervalIntegral.integral_const, sub_zero,
    sub_neg_eq_add, smul_eq_mul, mul_one, mul_zero]
  nlinarith [mul_pos (mul_pos two_pos Real.pi_pos) hL]

end Papers.arxiv_2512_23946
