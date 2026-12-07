module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Mass-Preserving Collocation Scheme for Kinetic Systems

This module formalizes the polynomial collocation spatial discretization, the Mass-Preserving
Collocation Method (MPCM), its exact numerical mass conservation theorem and local smooth
trajectory existence, the mass-drift failure mechanism of uncorrected standard collocation,
consistency and perturbation properties of the MPCM correction factor, first-kind Chebyshev
collocation nodes on $[0, 1]$, and the spacetime convergence and stochastic comparison metrics
from Bahid, Corona, and Rodriguez, *A Mass Preserving Numerical Scheme for Kinetic Equations that
Model Social Phenomena* (`arXiv:2512.10027v1`), all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2512.10027».collocBasis`, `reconstructPoly`, `reconstructDensity`,
  `collocWeight`, `discreteMass`: Lagrange basis polynomials (`Lagrange.basis`), nodal polynomial
  interpolants (`Lagrange.interpolate`), reconstructed densities, basis quadrature weights, and
  discrete mass, with Kronecker nodal evaluation, partition of unity, interpolatory quadrature
  exactness on degree `< N + 1`, and equivalence of discrete and continuous subsystem mass.
* `Papers.«arxiv-2512.10027».collocGainTensor`, `collocLossTensor`, `collocInflow`,
  `collocOutflowRate`, `standardCollocRHS`, `mpcmNumerator`, `mpcmDenominator`,
  `mpcmCorrectionFactor`, `mpcmRHS`: precomputed integral collocation tensors and right-hand sides
  for uncorrected collocation and MPCM.
* `Papers.«arxiv-2512.10027».sum_mpcmRHS_mul_weight_eq_zero`,
  `hasDerivAt_discreteMass_mpcm_eq_zero`, `hasDerivWithinAt_discreteMass_mpcm_eq_zero`,
  `discreteMass_mpcm_eq_initial`, `integral_reconstructDensity_mpcm_eq_initial`: exact time
  derivative vanishing and interval-wide conservation of discrete and reconstructed mass.
* `Papers.«arxiv-2512.10027».contDiffAt_mpcmRHS`, `exists_local_mpcm_solution`,
  `exists_concrete_mpcm_trajectory_two_subsystems`: smoothness of the MPCM vector field away from
  zero outflow and Picard–Lindelöf local $C^1$ trajectory existence on concrete integral tensors.
* `Papers.«arxiv-2512.10027».hasDerivAt_discreteMass_standardColloc`,
  `exists_mass_conserving_kernel_standardColloc_drift`,
  `mpcmDenominator_eq_double_integral_of_encounter_const_left`,
  `mpcmCorrectionFactor_eq_one_of_poly_inflow_outflow`, `abs_mpcmCorrectionFactor_sub_one_le`:
  standard collocation mass-drift rate, explicit unit-mass-conserving kernels exhibiting drift, and
  consistency and perturbation bounds for the MPCM correction factor.
* `Papers.«arxiv-2512.10027».chebyshevNode`, `chebyshevNode_mem_Ioo`, `strictMono_chebyshevNode`,
  `injective_chebyshevNode`, `kineticSpacetimeNorm`, `selfConvergenceMetric`,
  `stochasticDiffMetric`: shifted first-kind Chebyshev nodes on $[0, 1]$ and the spacetime $L^1$
  self-convergence and deterministic-vs-stochastic comparison pseudometrics.

## Source correspondence

* Section 4.1 (Equation (4)): `collocBasis`, `reconstructPoly`,
  `reconstructDensity`, `collocWeight`, `discreteMass`, `standardCollocRHS`.
* Section 4.2 (Equations (5)–(7), Algorithm 1, Proposition 2): `collocGainTensor`,
  `collocLossTensor`, `mpcmNumerator`, `mpcmDenominator`, `mpcmCorrectionFactor`, `mpcmRHS`,
  `hasDerivAt_discreteMass_mpcm_eq_zero`, `discreteMass_mpcm_eq_initial`,
  `integral_reconstructDensity_mpcm_eq_initial`.
* Appendix C and Section 4.2 consistency discussion:
  `hasDerivAt_discreteMass_standardColloc`, `exists_mass_conserving_kernel_standardColloc_drift`,
  `mpcmDenominator_eq_double_integral_of_encounter_const_left`,
  `mpcmCorrectionFactor_eq_one_of_poly_inflow_outflow`, `abs_mpcmCorrectionFactor_sub_one_le`.
* Section 5 (`chebyshevNode`, `selfConvergenceMetric`, Equation (10)):
  `chebyshevNode`, `kineticSpacetimeNorm`, `selfConvergenceMetric`, `stochasticDiffMetric`.
-/

public section

namespace Papers.arxiv_2512_10027

open MeasureTheory Polynomial
open scoped Finset Topology

/-! ### Section 4.1: Spatial discretization via Lagrange basis polynomials -/

/-- Lagrange basis polynomial $B_j^i \in \mathbb{R}[X]$ for node $j$ of subsystem $i$. -/
noncomputable def collocBasis {n N : ℕ} (nodes : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (j : Fin (N + 1)) : Polynomial ℝ :=
  Lagrange.basis Finset.univ (nodes i) j

theorem collocBasis_def {n N : ℕ} (nodes : Fin n → Fin (N + 1) → ℝ) (i : Fin n) (j : Fin (N + 1)) :
    collocBasis nodes i j = Lagrange.basis Finset.univ (nodes i) j := by rfl

/-- Polynomial density $P_i \in \mathbb{R}[X]$ interpolating `a i` at `nodes i`. -/
noncomputable def reconstructPoly {n N : ℕ} (nodes a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (nodes i) (a i)

theorem reconstructPoly_def {n N : ℕ} (nodes a : Fin n → Fin (N + 1) → ℝ) (i : Fin n) :
    reconstructPoly nodes a i = Lagrange.interpolate Finset.univ (nodes i) (a i) := by rfl

/-- Reconstructed microstate density $u \mapsto \sum_{j=0}^N a_{ij} B_j^i(u)$ for subsystem $i$. -/
noncomputable def reconstructDensity {n N : ℕ} (nodes a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (u : ℝ) : ℝ :=
  ∑ j : Fin (N + 1), a i j * (collocBasis nodes i j).eval u

theorem reconstructDensity_def {n N : ℕ} (nodes a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (u : ℝ) :
    reconstructDensity nodes a i u =
      ∑ j : Fin (N + 1), a i j * (collocBasis nodes i j).eval u := by rfl

/-- Collocation quadrature weight $w_{ij} = \int_{D_i} B_j^i(u)\,du$ over $D_i$. -/
noncomputable def collocWeight {n N : ℕ} (D : Fin n → Set ℝ)
    (nodes : Fin n → Fin (N + 1) → ℝ) (i : Fin n) (j : Fin (N + 1)) : ℝ :=
  ∫ u in D i, (collocBasis nodes i j).eval u

theorem collocWeight_def {n N : ℕ} (D : Fin n → Set ℝ) (nodes : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (j : Fin (N + 1)) :
    collocWeight D nodes i j = ∫ u in D i, (collocBasis nodes i j).eval u := by rfl

/-- Discrete total mass functional $\mathcal{M}(\{a\}) = \sum_i \sum_j a_{ij} w_{ij}$. -/
def discreteMass {n N : ℕ} (w a : Fin n → Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin (N + 1), a i j * w i j

theorem discreteMass_def {n N : ℕ} (w a : Fin n → Fin (N + 1) → ℝ) :
    discreteMass w a = ∑ i : Fin n, ∑ j : Fin (N + 1), a i j * w i j := by rfl

/-- Pointwise evaluation of `reconstructDensity` agrees with `Polynomial.eval` of `reconstructPoly`.
-/
theorem reconstructDensity_eq_eval_reconstructPoly {n N : ℕ}
    (nodes a : Fin n → Fin (N + 1) → ℝ) (i : Fin n) (u : ℝ) :
    reconstructDensity nodes a i u = (reconstructPoly nodes a i).eval u := by
  simp [reconstructDensity, reconstructPoly, collocBasis, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum]

/-- Diagonal Kronecker property $B_j^i(x_j^i) = 1$ for distinct subsystem collocation nodes. -/
@[simp, grind =]
theorem eval_collocBasis_self {n N : ℕ} {nodes : Fin n → Fin (N + 1) → ℝ} {i : Fin n}
    (hinj : Function.Injective (nodes i)) (j : Fin (N + 1)) :
    (collocBasis nodes i j).eval (nodes i j) = 1 :=
  Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ j)

/-- Off-diagonal Kronecker property $B_j^i(x_k^i) = 0$ for $j \neq k$. -/
@[simp]
theorem eval_collocBasis_of_ne {n N : ℕ} (nodes : Fin n → Fin (N + 1) → ℝ) (i : Fin n)
    {j k : Fin (N + 1)} (hjk : j ≠ k) :
    (collocBasis nodes i j).eval (nodes i k) = 0 :=
  Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)

/-- Kronecker delta formula $B_j^i(x_k^i) = \delta_{jk}$ for injective collocation nodes. -/
theorem eval_collocBasis_eq_ite {n N : ℕ} {nodes : Fin n → Fin (N + 1) → ℝ} {i : Fin n}
    (hinj : Function.Injective (nodes i)) (j k : Fin (N + 1)) :
    (collocBasis nodes i j).eval (nodes i k) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk; exact eval_collocBasis_self hinj j
  · exact eval_collocBasis_of_ne nodes i hjk

/-- Evaluating `reconstructDensity` at collocation node $x_j^i$ recovers $a_{ij}$. -/
@[simp]
theorem reconstructDensity_at_node {n N : ℕ} {nodes : Fin n → Fin (N + 1) → ℝ}
    (a : Fin n → Fin (N + 1) → ℝ) {i : Fin n} (hinj : Function.Injective (nodes i))
    (j : Fin (N + 1)) :
    reconstructDensity nodes a i (nodes i j) = a i j := by
  rw [reconstructDensity_eq_eval_reconstructPoly, reconstructPoly]
  exact Lagrange.eval_interpolate_at_node (a i) hinj.injOn (Finset.mem_univ j)

/-- Partition of unity $\sum_{j=0}^N B_j^i = 1$ in $\mathbb{R}[X]$ for injective nodes. -/
theorem sum_collocBasis_eq_one {n N : ℕ} {nodes : Fin n → Fin (N + 1) → ℝ} {i : Fin n}
    (hinj : Function.Injective (nodes i)) :
    ∑ j : Fin (N + 1), collocBasis nodes i j = 1 :=
  Lagrange.sum_basis hinj.injOn Finset.univ_nonempty

/-- Pointwise partition of unity $\sum_{j=0}^N B_j^i(u) = 1$ for all $u \in \mathbb{R}$. -/
theorem sum_eval_collocBasis_eq_one {n N : ℕ} {nodes : Fin n → Fin (N + 1) → ℝ} {i : Fin n}
    (hinj : Function.Injective (nodes i)) (u : ℝ) :
    ∑ j : Fin (N + 1), (collocBasis nodes i j).eval u = 1 := by
  rw [← Polynomial.eval_finsetSum, sum_collocBasis_eq_one hinj, Polynomial.eval_one]

/-- Degree bound $\deg(P_i) < N + 1$ for `reconstructPoly`. -/
theorem degree_reconstructPoly_lt {n N : ℕ} {nodes : Fin n → Fin (N + 1) → ℝ}
    (a : Fin n → Fin (N + 1) → ℝ) {i : Fin n} (hinj : Function.Injective (nodes i)) :
    (reconstructPoly nodes a i).degree < ↑(N + 1) := by
  simpa only [reconstructPoly, Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s := Finset.univ) (a i) hinj.injOn

private theorem integrableOn_eval_poly_of_isCompact (P : Polynomial ℝ) {s : Set ℝ}
    (hs : IsCompact s) : IntegrableOn (fun u ↦ P.eval u) s :=
  P.continuous.continuousOn.integrableOn_compact hs

private theorem continuous_reconstructDensity {n N : ℕ} (nodes a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) : Continuous (reconstructDensity nodes a i) := by
  rw [funext (reconstructDensity_eq_eval_reconstructPoly nodes a i)]
  exact (reconstructPoly nodes a i).continuous

/-- Interpolatory quadrature with `collocWeight` is exact on polynomials of degree `< N + 1` over
any compact domain $D_i$. -/
theorem sum_eval_mul_collocWeight_eq_integral_of_isCompact {n N : ℕ} {D : Fin n → Set ℝ}
    {nodes : Fin n → Fin (N + 1) → ℝ} {i : Fin n} (hD : IsCompact (D i))
    (hinj : Function.Injective (nodes i)) {P : Polynomial ℝ} (hdeg : P.degree < ↑(N + 1)) :
    ∑ j : Fin (N + 1), P.eval (nodes i j) * collocWeight D nodes i j = ∫ u in D i, P.eval u := by
  have hcard : P.degree < #(Finset.univ : Finset (Fin (N + 1))) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hdeg
  have hP := Lagrange.eq_interpolate (s := Finset.univ) (v := nodes i) hinj.injOn hcard
  have heval : (fun u : ℝ ↦ P.eval u) =
      fun u ↦ ∑ j : Fin (N + 1), P.eval (nodes i j) * (collocBasis nodes i j).eval u := by
    ext u; conv_lhs => rw [hP]
    simp [Lagrange.interpolate_apply, collocBasis, Polynomial.eval_finsetSum]
  rw [heval]; simp_rw [collocWeight, ← integral_const_mul]
  exact (integral_finsetSum _ fun j _ ↦
    (integrableOn_eval_poly_of_isCompact (collocBasis nodes i j) hD).const_mul _).symm

/-- Exactness of interpolatory quadrature on polynomials of degree `< N + 1` over $D_i = [\alpha,
\beta]$. -/
theorem sum_eval_mul_collocWeight_eq_integral_Icc {n N : ℕ} {D : Fin n → Set ℝ}
    {nodes : Fin n → Fin (N + 1) → ℝ} {i : Fin n} {α β : ℝ} (hD : D i = Set.Icc α β)
    (hinj : Function.Injective (nodes i)) {P : Polynomial ℝ} (hdeg : P.degree < ↑(N + 1)) :
    ∑ j : Fin (N + 1), P.eval (nodes i j) * collocWeight D nodes i j = ∫ u in D i, P.eval u :=
  sum_eval_mul_collocWeight_eq_integral_of_isCompact (hD ▸ isCompact_Icc) hinj hdeg

/-- On $D_i = [\mathrm{lo}_i, \mathrm{hi}_i]$ ($\mathrm{lo}_i \le \mathrm{hi}_i$), `collocWeight`
sums to $\mathrm{hi}_i - \mathrm{lo}_i$. -/
theorem sum_collocWeight_eq_sub {n N : ℕ} (lo hi : Fin n → ℝ)
    {nodes : Fin n → Fin (N + 1) → ℝ} {i : Fin n} (hinj : Function.Injective (nodes i))
    (hlo : lo i ≤ hi i) :
    ∑ j : Fin (N + 1), collocWeight (fun k ↦ Set.Icc (lo k) (hi k)) nodes i j = hi i - lo i := by
  have h1 : (1 : Polynomial ℝ).degree < ↑(N + 1) := by
    rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (Nat.succ_pos N)
  have hquad := sum_eval_mul_collocWeight_eq_integral_Icc (D := fun k ↦ Set.Icc (lo k) (hi k))
    rfl hinj h1
  simp only [Polynomial.eval_one, one_mul] at hquad
  rw [hquad, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hlo]

/-- On compact domains, `discreteMass` with `collocWeight` equals the sum of continuous integrals
of `reconstructDensity`. -/
theorem discreteMass_collocWeight_eq_sum_integral_of_isCompact {n N : ℕ} {D : Fin n → Set ℝ}
    (hD : ∀ i, IsCompact (D i)) (nodes a : Fin n → Fin (N + 1) → ℝ) :
    discreteMass (collocWeight D nodes) a =
      ∑ i : Fin n, ∫ u in D i, reconstructDensity nodes a i u := by
  unfold discreteMass collocWeight reconstructDensity
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← integral_const_mul]
  exact (integral_finsetSum _ fun j _ ↦
    (integrableOn_eval_poly_of_isCompact (collocBasis nodes i j) (hD i)).const_mul _).symm

/-- Exact equivalence between `discreteMass` and the continuous integral mass of
`reconstructDensity` on compact intervals $D_i = [\mathrm{lo}_i, \mathrm{hi}_i]$. -/
theorem discreteMass_collocWeight_eq_sum_integral {n N : ℕ} (lo hi : Fin n → ℝ)
    (nodes a : Fin n → Fin (N + 1) → ℝ) :
    discreteMass (collocWeight (fun i ↦ Set.Icc (lo i) (hi i)) nodes) a =
      ∑ i : Fin n, ∫ u in Set.Icc (lo i) (hi i), reconstructDensity nodes a i u :=
  discreteMass_collocWeight_eq_sum_integral_of_isCompact (fun _ ↦ isCompact_Icc) nodes a

/-! ### Section 4.2: Collocation tensors, standard collocation, and MPCM -/

/-- Type of precomputed collocation gain tensors $T_{ilmj}^{pq}$. -/
abbrev GainTensor (n N : ℕ) :=
  Fin n → Fin n → Fin n → Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℝ

/-- Type of precomputed collocation loss tensors $M_{ijlq}$. -/
abbrev LossTensor (n N : ℕ) :=
  Fin n → Fin (N + 1) → Fin n → Fin (N + 1) → ℝ

/-- Precomputed collocation gain tensor
$T_{ilmj}^{pq} = \int_{D_l}\int_{D_m} \eta_{lm}(x,y) K_{lm}^i(x,y,x_j^i) B_p^l(x) B_q^m(y)\,dy\,dx$.
-/
noncomputable def collocGainTensor {n N : ℕ} (D : Fin n → Set ℝ)
    (nodes : Fin n → Fin (N + 1) → ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ) : GainTensor n N := fun i l m j p q ↦
  ∫ x in D l, ∫ y in D m,
    η l m x y * K l m i x y (nodes i j) *
      (collocBasis nodes l p).eval x * (collocBasis nodes m q).eval y

theorem collocGainTensor_def {n N : ℕ} (D : Fin n → Set ℝ)
    (nodes : Fin n → Fin (N + 1) → ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ) (i l m : Fin n) (j p q : Fin (N + 1)) :
    collocGainTensor D nodes η K i l m j p q =
      ∫ x in D l, ∫ y in D m, η l m x y * K l m i x y (nodes i j) *
        (collocBasis nodes l p).eval x * (collocBasis nodes m q).eval y := by rfl

/-- Precomputed collocation loss tensor $M_{ijlq} = \int_{D_l} \eta_{il}(x_j^i, y) B_q^l(y)\,dy$. -/
noncomputable def collocLossTensor {n N : ℕ} (D : Fin n → Set ℝ)
    (nodes : Fin n → Fin (N + 1) → ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ) : LossTensor n N :=
  fun i j l q ↦ ∫ y in D l, η i l (nodes i j) y * (collocBasis nodes l q).eval y

theorem collocLossTensor_def {n N : ℕ} (D : Fin n → Set ℝ)
    (nodes : Fin n → Fin (N + 1) → ℝ) (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (i : Fin n) (j : Fin (N + 1)) (l : Fin n) (q : Fin (N + 1)) :
    collocLossTensor D nodes η i j l q =
      ∫ y in D l, η i l (nodes i j) y * (collocBasis nodes l q).eval y := by rfl

/-- Quadratic collocation inflow $\sum_{l,m} \sum_{p,q} T_{ilmj}^{pq} a_{lp} a_{mq}$ at $(i, j)$. -/
def collocInflow {n N : ℕ} (T : GainTensor n N) (a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (j : Fin (N + 1)) : ℝ :=
  ∑ l : Fin n, ∑ m : Fin n, ∑ p : Fin (N + 1), ∑ q : Fin (N + 1), T i l m j p q * a l p * a m q

theorem collocInflow_def {n N : ℕ} (T : GainTensor n N) (a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (j : Fin (N + 1)) :
    collocInflow T a i j =
      ∑ l : Fin n, ∑ m : Fin n, ∑ p : Fin (N + 1), ∑ q : Fin (N + 1),
        T i l m j p q * a l p * a m q := by rfl

/-- Linear collocation per-capita outflow rate $\sum_l \sum_q M_{ijlq} a_{lq}$ at $(i, j)$. -/
def collocOutflowRate {n N : ℕ} (M : LossTensor n N) (a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (j : Fin (N + 1)) : ℝ :=
  ∑ l : Fin n, ∑ q : Fin (N + 1), M i j l q * a l q

theorem collocOutflowRate_def {n N : ℕ} (M : LossTensor n N) (a : Fin n → Fin (N + 1) → ℝ)
    (i : Fin n) (j : Fin (N + 1)) :
    collocOutflowRate M a i j = ∑ l : Fin n, ∑ q : Fin (N + 1), M i j l q * a l q := by rfl

/-- Uncorrected (standard) collocation ODE right-hand side at node $(i, j)$. -/
def standardCollocRHS {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (a : Fin n → Fin (N + 1) → ℝ) (i : Fin n) (j : Fin (N + 1)) : ℝ :=
  collocInflow T a i j - a i j * collocOutflowRate M a i j

theorem standardCollocRHS_def {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (a : Fin n → Fin (N + 1) → ℝ) (i : Fin n) (j : Fin (N + 1)) :
    standardCollocRHS T M a i j = collocInflow T a i j - a i j * collocOutflowRate M a i j := by rfl

/-- Total weighted discrete inflow $A = \sum_{i,j} w_{ij} \mathrm{collocInflow}_{ij}$. -/
def mpcmNumerator {n N : ℕ} (T : GainTensor n N) (w a : Fin n → Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin (N + 1), w i j * collocInflow T a i j

theorem mpcmNumerator_def {n N : ℕ} (T : GainTensor n N) (w a : Fin n → Fin (N + 1) → ℝ) :
    mpcmNumerator T w a = ∑ i : Fin n, ∑ j : Fin (N + 1), w i j * collocInflow T a i j := by rfl

/-- Total weighted discrete outflow $B = \sum_{i,j} a_{ij} w_{ij} \mathrm{collocOutflowRate}_{ij}$.
-/
def mpcmDenominator {n N : ℕ} (M : LossTensor n N) (w a : Fin n → Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin (N + 1), a i j * w i j * collocOutflowRate M a i j

theorem mpcmDenominator_def {n N : ℕ} (M : LossTensor n N) (w a : Fin n → Fin (N + 1) → ℝ) :
    mpcmDenominator M w a =
      ∑ i : Fin n, ∑ j : Fin (N + 1), a i j * w i j * collocOutflowRate M a i j := by rfl

/-- MPCM mass-balance correction factor $C(\{a_{ij}\}) = A / B$. -/
noncomputable def mpcmCorrectionFactor {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w a : Fin n → Fin (N + 1) → ℝ) : ℝ :=
  mpcmNumerator T w a / mpcmDenominator M w a

theorem mpcmCorrectionFactor_def {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w a : Fin n → Fin (N + 1) → ℝ) :
    mpcmCorrectionFactor T M w a = mpcmNumerator T w a / mpcmDenominator M w a := by rfl

/-- Mass-Preserving Collocation Method (MPCM) ODE right-hand side at node $(i, j)$. -/
noncomputable def mpcmRHS {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w a : Fin n → Fin (N + 1) → ℝ) (i : Fin n) (j : Fin (N + 1)) : ℝ :=
  collocInflow T a i j - mpcmCorrectionFactor T M w a * a i j * collocOutflowRate M a i j

theorem mpcmRHS_def {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w a : Fin n → Fin (N + 1) → ℝ) (i : Fin n) (j : Fin (N + 1)) :
    mpcmRHS T M w a i j =
      collocInflow T a i j - mpcmCorrectionFactor T M w a * a i j * collocOutflowRate M a i j := by
  rfl

/-- When `mpcmCorrectionFactor = 1`, `mpcmRHS` coincides with `standardCollocRHS`. -/
theorem mpcmRHS_eq_standardCollocRHS_of_correctionFactor_eq_one {n N : ℕ}
    {T : GainTensor n N} {M : LossTensor n N} {w a : Fin n → Fin (N + 1) → ℝ}
    (hC : mpcmCorrectionFactor T M w a = 1) (i : Fin n) (j : Fin (N + 1)) :
    mpcmRHS T M w a i j = standardCollocRHS T M a i j := by
  simp [mpcmRHS, standardCollocRHS, hC]

/-! ### Exact numerical mass preservation of MPCM and local trajectory existence -/

/-- Exact cancellation of weighted MPCM nodal rates whenever `mpcmDenominator M w a ≠ 0`. -/
theorem sum_mpcmRHS_mul_weight_eq_zero {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w : Fin n → Fin (N + 1) → ℝ) {a : Fin n → Fin (N + 1) → ℝ}
    (hB : mpcmDenominator M w a ≠ 0) :
    ∑ i : Fin n, ∑ j : Fin (N + 1), mpcmRHS T M w a i j * w i j = 0 := by
  have hrew : (∑ i : Fin n, ∑ j : Fin (N + 1), mpcmRHS T M w a i j * w i j) =
      mpcmNumerator T w a - mpcmCorrectionFactor T M w a * mpcmDenominator M w a := by
    unfold mpcmRHS mpcmNumerator mpcmDenominator
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, mpcmCorrectionFactor, div_mul_cancel₀ _ hB, sub_self]

/-- Differentiating `discreteMass` along a differentiable nodal curve yields the weighted sum of
nodal derivatives. -/
theorem hasDerivAt_discreteMass {n N : ℕ} (w : Fin n → Fin (N + 1) → ℝ)
    {a : ℝ → Fin n → Fin (N + 1) → ℝ} {a' : Fin n → Fin (N + 1) → ℝ} {t : ℝ}
    (ha : ∀ i j, HasDerivAt (fun s ↦ a s i j) (a' i j) t) :
    HasDerivAt (fun s ↦ discreteMass w (a s)) (∑ i : Fin n, ∑ j : Fin (N + 1), a' i j * w i j) t :=
  HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (ha i j).mul_const (w i j)

/-- Within-set derivative counterpart of `hasDerivAt_discreteMass`. -/
theorem hasDerivWithinAt_discreteMass {n N : ℕ} (w : Fin n → Fin (N + 1) → ℝ)
    {a : ℝ → Fin n → Fin (N + 1) → ℝ} {a' : Fin n → Fin (N + 1) → ℝ} {S : Set ℝ} {t : ℝ}
    (ha : ∀ i j, HasDerivWithinAt (fun s ↦ a s i j) (a' i j) S t) :
    HasDerivWithinAt (fun s ↦ discreteMass w (a s))
      (∑ i : Fin n, ∑ j : Fin (N + 1), a' i j * w i j) S t :=
  HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ (ha i j).mul_const (w i j)

/-- Numerical mass preservation of MPCM: along any trajectory of the MPCM ODE system at a state
with nonzero outflow denominator, the time derivative of `discreteMass` vanishes identically. -/
theorem hasDerivAt_discreteMass_mpcm_eq_zero {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w : Fin n → Fin (N + 1) → ℝ) {a : ℝ → Fin n → Fin (N + 1) → ℝ} {t : ℝ}
    (ha : ∀ i j, HasDerivAt (fun s ↦ a s i j) (mpcmRHS T M w (a t) i j) t)
    (hB : mpcmDenominator M w (a t) ≠ 0) :
    HasDerivAt (fun s ↦ discreteMass w (a s)) 0 t :=
  sum_mpcmRHS_mul_weight_eq_zero T M w hB ▸ hasDerivAt_discreteMass w ha

/-- Within-set derivative form of numerical mass preservation for MPCM. -/
theorem hasDerivWithinAt_discreteMass_mpcm_eq_zero {n N : ℕ}
    (T : GainTensor n N) (M : LossTensor n N) (w : Fin n → Fin (N + 1) → ℝ)
    {a : ℝ → Fin n → Fin (N + 1) → ℝ} {S : Set ℝ} {t : ℝ}
    (ha : ∀ i j, HasDerivWithinAt (fun s ↦ a s i j) (mpcmRHS T M w (a t) i j) S t)
    (hB : mpcmDenominator M w (a t) ≠ 0) :
    HasDerivWithinAt (fun s ↦ discreteMass w (a s)) 0 S t :=
  sum_mpcmRHS_mul_weight_eq_zero T M w hB ▸ hasDerivWithinAt_discreteMass w ha

/-- Global-in-interval discrete mass invariance on $[0, T_f]$: any continuous curve on $[0, T_f]$
solving the MPCM ODE on $(0, T_f)$ with `mpcmDenominator M w (a s) ≠ 0` preserves
`discreteMass w (a t) = discreteMass w (a 0)` for every $t \in [0, T_f]$. -/
theorem discreteMass_mpcm_eq_initial {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w : Fin n → Fin (N + 1) → ℝ) {a : ℝ → Fin n → Fin (N + 1) → ℝ} {Tf : ℝ}
    (hcont : ContinuousOn a (Set.Icc 0 Tf))
    (hode : ∀ s ∈ Set.Ioo 0 Tf, ∀ i j, HasDerivAt (fun τ ↦ a τ i j) (mpcmRHS T M w (a s) i j) s)
    (hB : ∀ s ∈ Set.Ioo 0 Tf, mpcmDenominator M w (a s) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 Tf) :
    discreteMass w (a t) = discreteMass w (a 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hM_cont : Continuous (discreteMass w) := by unfold discreteMass; fun_prop
    have hf_cont : ContinuousOn (fun s ↦ discreteMass w (a s)) (Set.Icc 0 t) :=
      (hM_cont.comp_continuousOn hcont).mono (Set.Icc_subset_Icc_right ht.2)
    have hf_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun τ ↦ discreteMass w (a τ)) 0 s := fun s hs ↦
      hasDerivAt_discreteMass_mpcm_eq_zero T M w (hode s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
        (hB s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ discreteMass w (a s))
      (fun _ ↦ 0) ht_pos hf_cont hf_deriv
    rw [sub_zero, eq_comm, div_eq_zero_iff] at hslope
    exact hslope.elim sub_eq_zero.mp (fun ht0 ↦ absurd ht0 ht_pos.ne')

/-- Interval-wide discrete mass invariance for MPCM trajectories with `HasDerivWithinAt` on
`Set.Icc 0 Tf`. -/
theorem discreteMass_mpcm_eq_initial_of_hasDerivWithinAt {n N : ℕ}
    (T : GainTensor n N) (M : LossTensor n N) (w : Fin n → Fin (N + 1) → ℝ)
    {a : ℝ → Fin n → Fin (N + 1) → ℝ} {Tf : ℝ}
    (hode : ∀ s ∈ Set.Icc 0 Tf, ∀ i j,
      HasDerivWithinAt (fun τ ↦ a τ i j) (mpcmRHS T M w (a s) i j) (Set.Icc 0 Tf) s)
    (hB : ∀ s ∈ Set.Icc 0 Tf, mpcmDenominator M w (a s) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 Tf) :
    discreteMass w (a t) = discreteMass w (a 0) :=
  discreteMass_mpcm_eq_initial T M w
    (continuousOn_pi.mpr fun i ↦
      continuousOn_pi.mpr fun j s hs ↦ (hode s hs i j).continuousWithinAt)
    (fun s hs i j ↦ (hode s (Set.Ioo_subset_Icc_self hs) i j).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun s hs ↦ hB s (Set.Ioo_subset_Icc_self hs)) ht

/-- Specialization of MPCM mass conservation to `collocGainTensor`, `collocLossTensor`, and
`collocWeight` on compact intervals $D_i = [\mathrm{lo}_i, \mathrm{hi}_i]$: reconstructed
polynomial densities satisfy exact continuous integral mass conservation across $[0, T_f]$. -/
theorem integral_reconstructDensity_mpcm_eq_initial {n N : ℕ}
    (lo hi : Fin n → ℝ) (nodes : Fin n → Fin (N + 1) → ℝ)
    (η : Fin n → Fin n → ℝ → ℝ → ℝ) (K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ)
    {a : ℝ → Fin n → Fin (N + 1) → ℝ} {Tf : ℝ} (hcont : ContinuousOn a (Set.Icc 0 Tf))
    (hode : ∀ s ∈ Set.Ioo 0 Tf, ∀ i j,
      HasDerivAt (fun τ ↦ a τ i j)
        (mpcmRHS (collocGainTensor (fun k ↦ Set.Icc (lo k) (hi k)) nodes η K)
          (collocLossTensor (fun k ↦ Set.Icc (lo k) (hi k)) nodes η)
          (collocWeight (fun k ↦ Set.Icc (lo k) (hi k)) nodes) (a s) i j) s)
    (hB : ∀ s ∈ Set.Ioo 0 Tf,
      mpcmDenominator (collocLossTensor (fun k ↦ Set.Icc (lo k) (hi k)) nodes η)
        (collocWeight (fun k ↦ Set.Icc (lo k) (hi k)) nodes) (a s) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 Tf) :
    (∑ i : Fin n, ∫ u in Set.Icc (lo i) (hi i), reconstructDensity nodes (a t) i u) =
      ∑ i : Fin n, ∫ u in Set.Icc (lo i) (hi i), reconstructDensity nodes (a 0) i u := by
  rw [← discreteMass_collocWeight_eq_sum_integral, ← discreteMass_collocWeight_eq_sum_integral]
  exact discreteMass_mpcm_eq_initial _ _ _ hcont hode hB ht

private theorem contDiff_mpcmDenominator {n N : ℕ} {m : WithTop ℕ∞}
    (M : LossTensor n N) (w : Fin n → Fin (N + 1) → ℝ) : ContDiff ℝ m (mpcmDenominator M w) := by
  unfold mpcmDenominator collocOutflowRate; fun_prop

/-- Smoothness of the MPCM vector field: away from `mpcmDenominator M w a₀ = 0`, `mpcmRHS T M w`
is $C^\infty$ (`ContDiffAt ℝ ⊤`). -/
theorem contDiffAt_mpcmRHS {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w : Fin n → Fin (N + 1) → ℝ) {a₀ : Fin n → Fin (N + 1) → ℝ}
    (hB : mpcmDenominator M w a₀ ≠ 0) :
    ContDiffAt ℝ ⊤ (mpcmRHS T M w) a₀ := by
  have hnum : ContDiff ℝ ⊤ (mpcmNumerator T w) := by unfold mpcmNumerator collocInflow; fun_prop
  have hC : ContDiffAt ℝ ⊤ (mpcmCorrectionFactor T M w) a₀ :=
    hnum.contDiffAt.div (contDiff_mpcmDenominator M w).contDiffAt hB
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  unfold mpcmRHS
  have hin : ContDiffAt ℝ ⊤ (fun a ↦ collocInflow T a i j) a₀ := by
    unfold collocInflow; fun_prop
  have hout : ContDiffAt ℝ ⊤ (fun a ↦ collocOutflowRate M a i j) a₀ := by
    unfold collocOutflowRate; fun_prop
  have hcoord : ContDiffAt ℝ ⊤ (fun a : Fin n → Fin (N + 1) → ℝ ↦ a i j) a₀ := by fun_prop
  exact hin.sub ((hC.mul hcoord).mul hout)

/-- Local $C^1$ ODE existence and mass conservation for MPCM: for any `(T, M, w)` and initial state
`a₀` with `mpcmDenominator M w a₀ ≠ 0`, Picard–Lindelöf yields a local $C^1$ trajectory `a` on
$(-\varepsilon, \varepsilon)$ ($\varepsilon > 0$) starting at `a₀`, remaining in the non-singular
regime `mpcmDenominator M w (a t) ≠ 0`, and conserving `discreteMass` on $[0, \varepsilon / 2]$. -/
theorem exists_local_mpcm_solution {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w : Fin n → Fin (N + 1) → ℝ) {a₀ : Fin n → Fin (N + 1) → ℝ}
    (hB₀ : mpcmDenominator M w a₀ ≠ 0) :
    ∃ (ε : ℝ) (_ : 0 < ε) (a : ℝ → Fin n → Fin (N + 1) → ℝ),
      a 0 = a₀ ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ∀ i j, HasDerivAt (fun s ↦ a s i j) (mpcmRHS T M w (a t) i j) t) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, mpcmDenominator M w (a t) ≠ 0) ∧
      ContinuousOn a (Set.Icc 0 (ε / 2)) ∧
      ∀ t ∈ Set.Icc 0 (ε / 2), discreteMass w (a t) = discreteMass w a₀ := by
  obtain ⟨a, ha0, ε₁, hε₁, hderiv⟩ := ((contDiffAt_mpcmRHS T M w hB₀).of_le
    le_top).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hderiv
  have ha_cont0 : ContinuousAt a 0 := (hderiv 0 ⟨neg_lt_zero.mpr hε₁, hε₁⟩).continuousAt
  have hB_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), mpcmDenominator M w (a t) ≠ 0 :=
    ((contDiff_mpcmDenominator (m := ⊤) M w).continuous.continuousAt.comp ha_cont0).eventually_ne
      (by simpa [ha0] using hB₀)
  obtain ⟨δ, hδ, hB_ball⟩ := Metric.eventually_nhds_iff_ball.mp hB_nhds
  let ε := min ε₁ δ
  have hsub₁ : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₁) ε₁ :=
    Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hcoord : ∀ t ∈ Set.Ioo (-ε) ε, ∀ i j,
      HasDerivAt (fun s ↦ a s i j) (mpcmRHS T M w (a t) i j) t := fun t ht i j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hderiv t (hsub₁ ht)) i) j
  have hB_Ioo : ∀ t ∈ Set.Ioo (-ε) ε, mpcmDenominator M w (a t) ≠ 0 := fun t ht ↦
    hB_ball t ((Real.ball_eq_Ioo 0 δ).symm ▸ by
      simpa using Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht)
  have hIcc_sub : Set.Icc 0 (ε / 2) ⊆ Set.Ioo (-ε) ε :=
    fun t ht ↦ ⟨by linarith [ht.1, lt_min hε₁ hδ], by linarith [ht.2, lt_min hε₁ hδ]⟩
  have hcont_Icc : ContinuousOn a (Set.Icc 0 (ε / 2)) :=
    fun t ht ↦ (hderiv t (hsub₁ (hIcc_sub ht))).continuousAt.continuousWithinAt
  refine ⟨ε, lt_min hε₁ hδ, a, ha0, hcoord, hB_Ioo, hcont_Icc, fun t ht ↦ ha0 ▸ ?_⟩
  exact discreteMass_mpcm_eq_initial T M w hcont_Icc
    (fun s hs ↦ hcoord s (hIcc_sub (Set.Ioo_subset_Icc_self hs)))
    (fun s hs ↦ hB_Ioo s (hIcc_sub (Set.Ioo_subset_Icc_self hs))) ht

/-! ### Appendix C and Section 4.2: Standard collocation drift and consistency of $C(\{a_{ij}\})$ -/

/-- Exact mass-drift formula for standard (uncorrected) collocation: along any solution of
`standardCollocRHS`, the time derivative of `discreteMass` equals `mpcmNumerator - mpcmDenominator`.
-/
theorem hasDerivAt_discreteMass_standardColloc {n N : ℕ}
    (T : GainTensor n N) (M : LossTensor n N)
    (w : Fin n → Fin (N + 1) → ℝ) {a : ℝ → Fin n → Fin (N + 1) → ℝ} {t : ℝ}
    (ha : ∀ i j, HasDerivAt (fun s ↦ a s i j) (standardCollocRHS T M (a t) i j) t) :
    HasDerivAt (fun s ↦ discreteMass w (a s))
      (mpcmNumerator T w (a t) - mpcmDenominator M w (a t)) t := by
  have hrew : (∑ i : Fin n, ∑ j : Fin (N + 1), standardCollocRHS T M (a t) i j * w i j) =
      mpcmNumerator T w (a t) - mpcmDenominator M w (a t) := by
    unfold standardCollocRHS mpcmNumerator mpcmDenominator
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hrew ▸ hasDerivAt_discreteMass w ha

private theorem setIntegral_six_mul_one_sub_Icc_zero_one :
    ∫ u in Set.Icc (0 : ℝ) 1, 6 * u * (1 - u) = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * u * (1 - u)) u := fun u _ ↦ by
    convert ((hasDerivAt_pow 2 u).const_mul 3).sub ((hasDerivAt_pow 3 u).const_mul 2) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ 6 * u * (1 - u)).intervalIntegrable 0 1)]
  norm_num

/-- Explicit mass-conserving continuous kernel on $D_0 = [0, 1]$ ($n = 1, N = 1$, endpoints
$0, 1$, $\eta = 1$, $K(x, y, u) = 6 u (1 - u)$) satisfying unit-mass conservation
$\sum_i \int_{D_i} K_{hk}^i(x,y,u)\,du = 1$, where standard collocation suffers nonzero mass drift
(`mpcmNumerator = 0 ≠ 1 = mpcmDenominator`) while MPCM preserves mass (`mpcmDenominator = 1 ≠ 0`).
-/
theorem exists_mass_conserving_kernel_standardColloc_drift :
    ∃ (D : Fin 1 → Set ℝ) (nodes : Fin 1 → Fin 2 → ℝ)
      (η : Fin 1 → Fin 1 → ℝ → ℝ → ℝ) (K : Fin 1 → Fin 1 → Fin 1 → ℝ → ℝ → ℝ → ℝ)
      (a : Fin 1 → Fin 2 → ℝ),
      D 0 = Set.Icc 0 1 ∧ Function.Injective (nodes 0) ∧ (∀ j, nodes 0 j ∈ D 0) ∧
      (∀ h k i, ∀ x ∈ D h, ∀ y ∈ D k, ∀ u ∈ D i, 0 ≤ K h k i x y u) ∧
      (∀ h k, ∀ x ∈ D h, ∀ y ∈ D k, ∑ i : Fin 1, ∫ u in D i, K h k i x y u = 1) ∧
      mpcmNumerator (collocGainTensor D nodes η K) (collocWeight D nodes) a = 0 ∧
      mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a = 1 ∧
      mpcmNumerator (collocGainTensor D nodes η K) (collocWeight D nodes) a ≠
        mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a := by
  let D : Fin 1 → Set ℝ := fun _ ↦ Set.Icc 0 1
  let nodes : Fin 1 → Fin 2 → ℝ := fun _ j ↦ (j : ℝ)
  let η : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
  let K : Fin 1 → Fin 1 → Fin 1 → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ _ u ↦ 6 * u * (1 - u)
  let a : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hinj : Function.Injective (nodes 0) :=
    fun _ _ hjk ↦ Fin.ext (Nat.cast_injective (R := ℝ) hjk)
  have hwsum : ∑ j : Fin 2, collocWeight D nodes 0 j = 1 := by
    simpa [D] using sum_collocWeight_eq_sub (n := 1) (N := 1) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      hinj zero_le_one
  have hGain0 : ∀ j p q : Fin 2, collocGainTensor D nodes η K 0 0 0 j p q = 0 := fun j _ _ ↦ by
    have hnodeK : 6 * nodes 0 j * (1 - nodes 0 j) = 0 := by fin_cases j <;> norm_num [nodes]
    simp [collocGainTensor, η, K, hnodeK]
  have hLoss : ∀ j q : Fin 2, collocLossTensor D nodes η 0 j 0 q = collocWeight D nodes 0 q :=
    fun _ _ ↦ by simp [collocLossTensor, collocWeight, η]
  have hA : mpcmNumerator (collocGainTensor D nodes η K) (collocWeight D nodes) a = 0 := by
    simp [mpcmNumerator, collocInflow, hGain0]
  have hB : mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a = 1 := by
    unfold mpcmDenominator collocOutflowRate
    simp_rw [Fin.sum_univ_one, a, hLoss, mul_one, one_mul, ← Finset.sum_mul, hwsum, one_mul]
  refine ⟨D, nodes, η, K, a, rfl, hinj, fun j ↦ by fin_cases j <;> simp [nodes, D],
    fun _ _ _ _ _ _ _ u hu ↦ by nlinarith [hu.1, hu.2],
    fun _ _ _ _ _ _ ↦ by simp [D, K, setIntegral_six_mul_one_sub_Icc_zero_one],
    hA, hB, by rw [hA, hB]; norm_num⟩

/-- Non-vacuous concrete two-subsystem ($n = 2, N = 1$) MPCM trajectory witness built from
genuine continuous integral tensors `collocGainTensor`, `collocLossTensor`, and `collocWeight` on
$D_i = [0, 1]$, jointly inhabiting all hypotheses of MPCM mass conservation. -/
theorem exists_concrete_mpcm_trajectory_two_subsystems :
    ∃ (nodes : Fin 2 → Fin 2 → ℝ) (η : Fin 2 → Fin 2 → ℝ → ℝ → ℝ)
      (K : Fin 2 → Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℝ) (a₀ : Fin 2 → Fin 2 → ℝ)
      (ε : ℝ) (_ : 0 < ε) (a : ℝ → Fin 2 → Fin 2 → ℝ),
      (∀ i, Function.Injective (nodes i)) ∧
      (∀ h k, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ∑ i : Fin 2, ∫ u in Set.Icc (0 : ℝ) 1, K h k i x y u = 1) ∧
      a 0 = a₀ ∧
      mpcmDenominator (collocLossTensor (fun _ ↦ Set.Icc 0 1) nodes η)
        (collocWeight (fun _ ↦ Set.Icc 0 1) nodes) a₀ = 1 ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ∀ i j,
        HasDerivAt (fun s ↦ a s i j)
          (mpcmRHS (collocGainTensor (fun _ ↦ Set.Icc 0 1) nodes η K)
            (collocLossTensor (fun _ ↦ Set.Icc 0 1) nodes η)
            (collocWeight (fun _ ↦ Set.Icc 0 1) nodes) (a t) i j) t) ∧
      (∀ t ∈ Set.Icc 0 (ε / 2),
        (∑ i : Fin 2, ∫ u in Set.Icc (0 : ℝ) 1, reconstructDensity nodes (a t) i u) = 1) := by
  let D : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
  let nodes : Fin 2 → Fin 2 → ℝ := fun _ j ↦ (j : ℝ)
  let η : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
  let K : Fin 2 → Fin 2 → Fin 2 → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ _ u ↦ 3 * u * (1 - u)
  let a₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hinj : ∀ i : Fin 2, Function.Injective (nodes i) :=
    fun _ _ _ hjk ↦ Fin.ext (Nat.cast_injective (R := ℝ) hjk)
  have hw : ∀ i : Fin 2, ∑ j : Fin 2, collocWeight D nodes i j = 1 := fun i ↦ by
    simpa [D] using sum_collocWeight_eq_sub (n := 2) (N := 1) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (hinj i) zero_le_one
  have hLoss : ∀ i j l q, collocLossTensor D nodes η i j l q = collocWeight D nodes l q :=
    fun _ _ _ _ ↦ by simp [collocLossTensor, collocWeight, η]
  have hout : ∀ i j, collocOutflowRate (collocLossTensor D nodes η) a₀ i j = 1 := fun _ _ ↦ by
    unfold collocOutflowRate; simp_rw [a₀, hLoss, ← Finset.sum_mul]; simp [hw]
  have hM₀ : discreteMass (collocWeight D nodes) a₀ = 1 := by
    unfold discreteMass; simp_rw [a₀, ← Finset.mul_sum]; simp [hw]
  have hB₀ : mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a₀ = 1 := by
    unfold mpcmDenominator; simp_rw [hout, mul_one]; exact hM₀
  obtain ⟨ε, hε, a, ha0, hode, hB_Ioo, hcont_Icc, _⟩ :=
    exists_local_mpcm_solution
      (collocGainTensor D nodes η K) (collocLossTensor D nodes η) (collocWeight D nodes)
      (a₀ := a₀) (by rw [hB₀]; exact one_ne_zero)
  have hIcc_sub : Set.Icc 0 (ε / 2) ⊆ Set.Ioo (-ε) ε :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨nodes, η, K, a₀, ε, hε, a, hinj, ?_, ha0, hB₀, hode, fun t ht ↦ ?_⟩
  · intro _ _ _ _ _ _
    have heq : (fun u : ℝ ↦ 3 * u * (1 - u)) = fun u ↦ (1 / 2 : ℝ) * (6 * u * (1 - u)) := by
      ext u; ring
    have h3 : ∫ u in Set.Icc (0 : ℝ) 1, 3 * u * (1 - u) = 1 / 2 := by
      rw [heq, integral_const_mul, setIntegral_six_mul_one_sub_Icc_zero_one]; ring
    simp [K, h3]
  · rw [integral_reconstructDensity_mpcm_eq_initial (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) nodes η K
      hcont_Icc (fun s hs ↦ hode s (hIcc_sub (Set.Ioo_subset_Icc_self hs)))
      (fun s hs ↦ hB_Ioo s (hIcc_sub (Set.Ioo_subset_Icc_self hs))) ht,
      ← discreteMass_collocWeight_eq_sum_integral, ha0, hM₀]

/-- Zero-error quadrature identity for `mpcmDenominator` when $\eta_{il}(x, y)$ is independent of
$x$ on compact microstate domains $D_i$. -/
theorem mpcmDenominator_eq_double_integral_of_encounter_const_left {n N : ℕ}
    {D : Fin n → Set ℝ} (hD : ∀ i, IsCompact (D i))
    {nodes : Fin n → Fin (N + 1) → ℝ} (hnodes : ∀ i j, nodes i j ∈ D i)
    {η : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hη_const : ∀ i l, ∀ x ∈ D i, ∀ y ∈ D l, η i l x y = η i l 0 y)
    (hη_int : ∀ i l, IntegrableOn (fun y ↦ η i l 0 y) (D l)) (a : Fin n → Fin (N + 1) → ℝ) :
    mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a =
      ∑ i : Fin n, ∑ l : Fin n,
        (∫ u in D i, reconstructDensity nodes a i u) *
          (∫ y in D l, η i l 0 y * reconstructDensity nodes a l y) := by
  have hloss_eq : ∀ i j l q, collocLossTensor D nodes η i j l q =
      ∫ y in D l, η i l 0 y * (collocBasis nodes l q).eval y := fun i j l q ↦
    setIntegral_congr_fun (hD l).measurableSet fun y hy ↦ by
      rw [hη_const i l (nodes i j) (hnodes i j) y hy]
  have houtflow : ∀ i j, collocOutflowRate (collocLossTensor D nodes η) a i j =
      ∑ l : Fin n, ∫ y in D l, η i l 0 y * reconstructDensity nodes a l y := fun i j ↦ by
    unfold collocOutflowRate; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [hloss_eq, ← integral_mul_const]
    rw [← integral_finsetSum _ fun q _ ↦ ((hη_int i l).mul_continuousOn
      (collocBasis nodes l q).continuous.continuousOn (hD l)).mul_const _]
    exact setIntegral_congr_fun (hD l).measurableSet fun y _ ↦ by
      simp [reconstructDensity, Finset.mul_sum, mul_left_comm, mul_comm]
  unfold mpcmDenominator; simp_rw [houtflow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, Finset.mul_sum]
  have hmass_i : ∑ j : Fin (N + 1), a i j * collocWeight D nodes i j =
      ∫ u in D i, reconstructDensity nodes a i u := by
    unfold collocWeight reconstructDensity; simp_rw [← integral_const_mul]
    exact (integral_finsetSum _ fun j _ ↦
      (integrableOn_eval_poly_of_isCompact (collocBasis nodes i j) (hD i)).const_mul _).symm
  simp_rw [hmass_i]

/-- Exact consistency of the MPCM correction factor ($C(\{a_{ij}\}) = 1$): whenever the continuous
inflow and outflow profiles associated with `reconstructDensity nodes a` agree on each compact
$D_i$ with polynomials of degree `< N + 1` and $K$ satisfies unit-mass conservation
$\sum_i \int_{D_i} K_{lm}^i(x,y,u)\,du = 1$, `mpcmCorrectionFactor = 1` whenever `B ≠ 0`. -/
theorem mpcmCorrectionFactor_eq_one_of_poly_inflow_outflow {n N : ℕ}
    {D : Fin n → Set ℝ} (hD : ∀ i, IsCompact (D i))
    {nodes : Fin n → Fin (N + 1) → ℝ} (hinj : ∀ i, Function.Injective (nodes i))
    (hnodes : ∀ i j, nodes i j ∈ D i)
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {K : Fin n → Fin n → Fin n → ℝ → ℝ → ℝ → ℝ}
    {a : Fin n → Fin (N + 1) → ℝ}
    (hη_int : ∀ i l, ∀ u ∈ D i, IntegrableOn (fun y ↦ η i l u y) (D l))
    (hK_slice : ∀ l m i, ∀ u ∈ D i,
      IntegrableOn (fun p : ℝ × ℝ ↦ η l m p.1 p.2 * K l m i p.1 p.2 u)
        (D l ×ˢ D m) (volume.prod volume))
    (hK_prod : ∀ l m i,
      IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ η l m p.1.1 p.1.2 * K l m i p.1.1 p.1.2 p.2)
        ((D l ×ˢ D m) ×ˢ D i) ((volume.prod volume).prod volume))
    (hK_mass : ∀ l m, ∀ x ∈ D l, ∀ y ∈ D m, ∑ i : Fin n, ∫ u in D i, K l m i x y u = 1)
    {Pgain Ploss : Fin n → Polynomial ℝ}
    (hdeg_gain : ∀ i, (Pgain i).degree < ↑(N + 1)) (hdeg_loss : ∀ i, (Ploss i).degree < ↑(N + 1))
    (hPgain : ∀ i, ∀ u ∈ D i,
      (∑ l : Fin n, ∑ m : Fin n, ∫ x in D l, ∫ y in D m,
        η l m x y * K l m i x y u *
          reconstructDensity nodes a l x * reconstructDensity nodes a m y) = (Pgain i).eval u)
    (hPloss : ∀ i, ∀ u ∈ D i,
      reconstructDensity nodes a i u *
        (∑ l : Fin n, ∫ y in D l, η i l u y * reconstructDensity nodes a l y) = (Ploss i).eval u)
    (hB : mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a ≠ 0) :
    mpcmCorrectionFactor
      (collocGainTensor D nodes η K) (collocLossTensor D nodes η) (collocWeight D nodes) a = 1 := by
  have hDcpt2 : ∀ l m, IsCompact (D l ×ˢ D m) := fun l m ↦ (hD l).prod (hD m)
  have hcont2 : ∀ l m, ContinuousOn
      (fun z : ℝ × ℝ ↦ reconstructDensity nodes a l z.1 * reconstructDensity nodes a m z.2)
      (D l ×ˢ D m) := fun l m ↦
    (((continuous_reconstructDensity nodes a l).comp continuous_fst).mul
      ((continuous_reconstructDensity nodes a m).comp continuous_snd)).continuousOn
  have hinflow_node : ∀ i j,
      collocInflow (collocGainTensor D nodes η K) a i j = (Pgain i).eval (nodes i j) := by
    intro i j; rw [← hPgain i (nodes i j) (hnodes i j)]; unfold collocInflow
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hterm_int : ∀ p q : Fin (N + 1), IntegrableOn
        (fun z : ℝ × ℝ ↦ η l m z.1 z.2 * K l m i z.1 z.2 (nodes i j) *
          (collocBasis nodes l p).eval z.1 * (collocBasis nodes m q).eval z.2)
        (D l ×ˢ D m) (volume.prod volume) := fun p q ↦ by
      have hcont_pq : ContinuousOn
          (fun z : ℝ × ℝ ↦ (collocBasis nodes l p).eval z.1 * (collocBasis nodes m q).eval z.2)
          (D l ×ˢ D m) :=
        (((collocBasis nodes l p).continuous.comp continuous_fst).mul
          ((collocBasis nodes m q).continuous.comp continuous_snd)).continuousOn
      simpa only [mul_assoc] using
        (hK_slice l m i (nodes i j) (hnodes i j)).mul_continuousOn hcont_pq (hDcpt2 l m)
    have h2 : ∀ p : Fin (N + 1),
        (∑ q : Fin (N + 1), collocGainTensor D nodes η K i l m j p q * a l p * a m q) =
          ∫ z in D l ×ˢ D m, (∑ q : Fin (N + 1),
            η l m z.1 z.2 * K l m i z.1 z.2 (nodes i j) * (collocBasis nodes l p).eval z.1 *
              (collocBasis nodes m q).eval z.2 * a l p * a m q) ∂volume.prod volume := fun p ↦ by
      have h1 : ∀ q : Fin (N + 1), collocGainTensor D nodes η K i l m j p q * a l p * a m q =
          ∫ z in D l ×ˢ D m, (η l m z.1 z.2 * K l m i z.1 z.2 (nodes i j) *
            (collocBasis nodes l p).eval z.1 * (collocBasis nodes m q).eval z.2 *
            a l p * a m q) ∂volume.prod volume := fun q ↦ by
        unfold collocGainTensor
        rw [← setIntegral_prod _ (hterm_int p q), ← integral_mul_const, ← integral_mul_const]
      simp_rw [h1]
      exact (integral_finsetSum _ fun q _ ↦ ((hterm_int p q).mul_const _).mul_const _).symm
    simp_rw [h2]
    rw [← integral_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun q _ ↦ ((hterm_int p q).mul_const _).mul_const _]
    have hfull_int : IntegrableOn
        (fun z : ℝ × ℝ ↦ η l m z.1 z.2 * K l m i z.1 z.2 (nodes i j) *
          reconstructDensity nodes a l z.1 * reconstructDensity nodes a m z.2)
        (D l ×ˢ D m) (volume.prod volume) := by
      simpa only [mul_assoc] using
        (hK_slice l m i (nodes i j) (hnodes i j)).mul_continuousOn (hcont2 l m) (hDcpt2 l m)
    rw [← setIntegral_prod _ hfull_int]
    refine setIntegral_congr_fun (hDcpt2 l m).measurableSet fun z _ ↦ ?_
    unfold reconstructDensity
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hA_eq : mpcmNumerator (collocGainTensor D nodes η K) (collocWeight D nodes) a =
      ∑ i : Fin n, ∫ u in D i, ∑ l : Fin n, ∑ m : Fin n, ∫ x in D l, ∫ y in D m,
        η l m x y * K l m i x y u *
          reconstructDensity nodes a l x * reconstructDensity nodes a m y := by
    unfold mpcmNumerator; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrew_i : (∑ j : Fin (N + 1),
        collocWeight D nodes i j * collocInflow (collocGainTensor D nodes η K) a i j) =
        ∑ j : Fin (N + 1), (Pgain i).eval (nodes i j) * collocWeight D nodes i j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hinflow_node i j, mul_comm]
    rw [hrew_i, sum_eval_mul_collocWeight_eq_integral_of_isCompact (hD i) (hinj i) (hdeg_gain i)]
    exact setIntegral_congr_fun (hD i).measurableSet fun u hu ↦ (hPgain i u hu).symm
  have hout_node : ∀ i j,
      a i j * collocOutflowRate (collocLossTensor D nodes η) a i j =
        (Ploss i).eval (nodes i j) := by
    intro i j; rw [← hPloss i (nodes i j) (hnodes i j), reconstructDensity_at_node a (hinj i) j]
    congr 1; unfold collocOutflowRate collocLossTensor; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun q _ ↦ ((hη_int i l (nodes i j) (hnodes i j)).mul_continuousOn
      (collocBasis nodes l q).continuous.continuousOn (hD l)).mul_const _]
    exact setIntegral_congr_fun (hD l).measurableSet fun y _ ↦ by
      simp [reconstructDensity, Finset.mul_sum, mul_left_comm, mul_comm]
  have hB_eq : mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a =
      ∑ i : Fin n, ∫ u in D i, reconstructDensity nodes a i u *
        ∑ l : Fin n, ∫ y in D l, η i l u y * reconstructDensity nodes a l y := by
    unfold mpcmDenominator; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrew_i : (∑ j : Fin (N + 1), a i j * collocWeight D nodes i j *
        collocOutflowRate (collocLossTensor D nodes η) a i j) =
        ∑ j : Fin (N + 1), (Ploss i).eval (nodes i j) * collocWeight D nodes i j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_right_comm, hout_node i j]
    rw [hrew_i, sum_eval_mul_collocWeight_eq_integral_of_isCompact (hD i) (hinj i) (hdeg_loss i)]
    exact setIntegral_congr_fun (hD i).measurableSet fun u hu ↦ (hPloss i u hu).symm
  have hg3_int : ∀ l m i, Integrable
      (fun p : (ℝ × ℝ) × ℝ ↦ η l m p.1.1 p.1.2 * K l m i p.1.1 p.1.2 p.2 *
        reconstructDensity nodes a l p.1.1 * reconstructDensity nodes a m p.1.2)
      ((volume.prod volume).restrict (D l ×ˢ D m) |>.prod (volume.restrict (D i))) := by
    intro l m i; rw [Measure.prod_restrict, ← IntegrableOn]
    have hcont3 : ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦
          reconstructDensity nodes a l p.1.1 * reconstructDensity nodes a m p.1.2)
        ((D l ×ˢ D m) ×ˢ D i) :=
      (((continuous_reconstructDensity nodes a l).comp (continuous_fst.comp continuous_fst)).mul
        ((continuous_reconstructDensity nodes a m).comp
          (continuous_snd.comp continuous_fst))).continuousOn
    simpa only [mul_assoc] using (hK_prod l m i).mul_continuousOn hcont3 ((hDcpt2 l m).prod (hD i))
  have hpull : ∀ l m i (z : ℝ × ℝ) u,
      η l m z.1 z.2 * K l m i z.1 z.2 u *
        reconstructDensity nodes a l z.1 * reconstructDensity nodes a m z.2 =
        (η l m z.1 z.2 * reconstructDensity nodes a l z.1 *
          reconstructDensity nodes a m z.2) * K l m i z.1 z.2 u := fun _ _ _ _ _ ↦ by ring
  have hint_xy : ∀ l m i : Fin n, IntegrableOn
      (fun z : ℝ × ℝ ↦ η l m z.1 z.2 * reconstructDensity nodes a l z.1 *
        reconstructDensity nodes a m z.2 * ∫ u in D i, K l m i z.1 z.2 u)
      (D l ×ˢ D m) (volume.prod volume) := fun l m i ↦
    (hg3_int l m i).integral_prod_left.congr (Filter.Eventually.of_forall fun z ↦ by
      simp_rw [hpull l m i z, integral_const_mul])
  have htot_int : ∀ l m : Fin n, IntegrableOn
      (fun z : ℝ × ℝ ↦
        η l m z.1 z.2 * reconstructDensity nodes a l z.1 * reconstructDensity nodes a m z.2)
      (D l ×ˢ D m) (volume.prod volume) := fun l m ↦ by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hint_xy l m i).congr ?_
    filter_upwards [ae_restrict_mem (hDcpt2 l m).measurableSet] with z hz
    rw [← Finset.mul_sum, hK_mass l m z.1 hz.1 z.2 hz.2, mul_one]
  have hAB_eq : mpcmNumerator (collocGainTensor D nodes η K) (collocWeight D nodes) a =
      mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a := by
    rw [hA_eq, hB_eq]
    have hswap_i : ∀ i,
        (∫ u in D i, ∑ l : Fin n, ∑ m : Fin n, ∫ x in D l, ∫ y in D m,
          η l m x y * K l m i x y u *
            reconstructDensity nodes a l x * reconstructDensity nodes a m y) =
          ∑ l : Fin n, ∑ m : Fin n, ∫ x in D l, ∫ y in D m,
            η l m x y * reconstructDensity nodes a l x * reconstructDensity nodes a m y *
              (∫ u in D i, K l m i x y u) := fun i ↦ by
      have hslice_eq : ∀ u ∈ D i,
          (∑ l : Fin n, ∑ m : Fin n, ∫ x in D l, ∫ y in D m,
            η l m x y * K l m i x y u *
              reconstructDensity nodes a l x * reconstructDensity nodes a m y) =
            ∑ l : Fin n, ∑ m : Fin n, ∫ z in D l ×ˢ D m,
              (η l m z.1 z.2 * K l m i z.1 z.2 u *
                reconstructDensity nodes a l z.1 * reconstructDensity nodes a m z.2)
                ∂volume.prod volume := fun u hu ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
          have hint_slice : IntegrableOn
              (fun z : ℝ × ℝ ↦ η l m z.1 z.2 * K l m i z.1 z.2 u *
                reconstructDensity nodes a l z.1 * reconstructDensity nodes a m z.2)
              (D l ×ˢ D m) (volume.prod volume) := by
            simpa only [mul_assoc] using
              (hK_slice l m i u hu).mul_continuousOn (hcont2 l m) (hDcpt2 l m)
          exact (setIntegral_prod _ hint_slice).symm
      rw [setIntegral_congr_fun (hD i).measurableSet hslice_eq]
      have hint_u : ∀ l m : Fin n, IntegrableOn (fun u ↦ ∫ z in D l ×ˢ D m,
          (η l m z.1 z.2 * K l m i z.1 z.2 u * reconstructDensity nodes a l z.1 *
            reconstructDensity nodes a m z.2) ∂volume.prod volume) (D i) :=
        fun l m ↦ (hg3_int l m i).integral_prod_right
      rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hint_u l m]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum _ fun m _ ↦ hint_u l m]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← integral_prod_symm _ (hg3_int l m i), integral_prod _ (hg3_int l m i),
        ← setIntegral_prod _ (hint_xy l m i)]
      exact setIntegral_congr_fun (hDcpt2 l m).measurableSet fun z _ ↦ by
        simp_rw [hpull l m i z, integral_const_mul]
    simp_rw [hswap_i]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    have hlhs : (∑ m : Fin n, ∑ i : Fin n, ∫ x in D l, ∫ y in D m,
        η l m x y * reconstructDensity nodes a l x * reconstructDensity nodes a m y *
          (∫ u in D i, K l m i x y u)) =
        ∑ m : Fin n, ∫ x in D l, ∫ y in D m,
          η l m x y * reconstructDensity nodes a l x * reconstructDensity nodes a m y := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [fun i ↦ (setIntegral_prod _ (hint_xy l m i)).symm]
      rw [← integral_finsetSum _ fun i _ ↦ hint_xy l m i, ← setIntegral_prod _ (htot_int l m)]
      refine setIntegral_congr_fun (hDcpt2 l m).measurableSet fun z hz ↦ ?_
      rw [← Finset.mul_sum, hK_mass l m z.1 hz.1 z.2 hz.2, mul_one]
    rw [hlhs]; symm
    have hfactor : ∀ u : ℝ, reconstructDensity nodes a l u *
        (∑ m : Fin n, ∫ y in D m, η l m u y * reconstructDensity nodes a m y) =
        ∑ m : Fin n, ∫ y in D m,
          η l m u y * reconstructDensity nodes a l u * reconstructDensity nodes a m y := fun u ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (hD m).measurableSet fun _ _ ↦ by ring
    simp_rw [hfactor]; refine integral_finsetSum _ fun m _ ↦ ?_
    have htot := htot_int l m
    rw [IntegrableOn, ← Measure.prod_restrict] at htot
    exact htot.integral_prod_left
  rw [mpcmCorrectionFactor, hAB_eq, div_self hB]

/-- Quantitative perturbation bound $|A / B - 1| \le (|A - I| + |B - I|) / |B|$ for $B \neq 0$. -/
private theorem abs_div_sub_one_le_of_target (A B I : ℝ) (hB : B ≠ 0) :
    |A / B - 1| ≤ (|A - I| + |B - I|) / |B| := by
  have h2 : A - B = (A - I) - (B - I) := by ring
  rw [div_sub_one hB, abs_div, h2]
  exact div_le_div_of_nonneg_right (abs_sub (A - I) (B - I)) (abs_pos.mpr hB).le

/-- Quantitative perturbation bound for `mpcmCorrectionFactor`:
$|C(\{a_{ij}\}) - 1| \le (|A - I| + |B - I|) / |B|$ whenever `B ≠ 0`. -/
theorem abs_mpcmCorrectionFactor_sub_one_le {n N : ℕ} (T : GainTensor n N) (M : LossTensor n N)
    (w a : Fin n → Fin (N + 1) → ℝ) (I : ℝ) (hB : mpcmDenominator M w a ≠ 0) :
    |mpcmCorrectionFactor T M w a - 1| ≤
      (|mpcmNumerator T w a - I| + |mpcmDenominator M w a - I|) / |mpcmDenominator M w a| :=
  abs_div_sub_one_le_of_target _ _ I hB

/-! ### Section 5: First-kind Chebyshev collocation nodes and comparison metrics -/

/-- Shifted first-kind Chebyshev collocation node on $[0, 1]$:
$x_j = \frac{1}{2}\bigl(1 - \cos\frac{(2j + 1)\pi}{2(N + 1)}\bigr)$ for $j \in \{0, \dots, N\}$. -/
noncomputable def chebyshevNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  (1 - Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (N + 1 : ℝ)))) / 2

theorem chebyshevNode_def (N : ℕ) (j : Fin (N + 1)) :
    chebyshevNode N j =
      (1 - Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (N + 1 : ℝ)))) / 2 := by rfl

private theorem chebyshevAngle_mem_Ioo (N : ℕ) (j : Fin (N + 1)) :
    ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (N + 1 : ℝ)) ∈ Set.Ioo 0 Real.pi := by
  have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hden_pos : (0 : ℝ) < 2 * (N + 1 : ℝ) := by positivity
  refine ⟨by positivity, (div_lt_iff₀ hden_pos).mpr ?_⟩
  calc
    (2 * (j : ℝ) + 1) * Real.pi < (2 * (N : ℝ) + 2) * Real.pi :=
      mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
    _ = Real.pi * (2 * ((N : ℝ) + 1)) := by ring

/-- Every shifted first-kind Chebyshev collocation node lies strictly inside $(0, 1)$. -/
theorem chebyshevNode_mem_Ioo (N : ℕ) (j : Fin (N + 1)) :
    chebyshevNode N j ∈ Set.Ioo 0 1 := by
  obtain ⟨hθ0, hθpi⟩ := chebyshevAngle_mem_Ioo N j
  have hcos_lt_one : Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (N + 1 : ℝ))) < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hθpi.le⟩ hθ0
    rwa [Real.cos_zero] at hlt
  have hneg_one_lt_cos : -1 < Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (N + 1 : ℝ))) := by
    have hgt := Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) hθpi
    rwa [Real.cos_pi] at hgt
  unfold chebyshevNode; exact ⟨by linarith, by linarith⟩

/-- Every shifted first-kind Chebyshev collocation node belongs to $[0, 1]$. -/
theorem chebyshevNode_mem_Icc (N : ℕ) (j : Fin (N + 1)) :
    chebyshevNode N j ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (chebyshevNode_mem_Ioo N j)

/-- The shifted first-kind Chebyshev collocation nodes are strictly increasing with index $j$. -/
theorem strictMono_chebyshevNode (N : ℕ) : StrictMono (chebyshevNode N) := by
  intro j k hjk
  have hj_θ := chebyshevAngle_mem_Ioo N j
  have hk_θ := chebyshevAngle_mem_Ioo N k
  have hjk_real : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
  have hθ_lt : ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (N + 1 : ℝ)) <
      ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (N + 1 : ℝ)) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) (by positivity)
  have hcos_gt := Real.strictAntiOn_cos ⟨hj_θ.1.le, hj_θ.2.le⟩ ⟨hk_θ.1.le, hk_θ.2.le⟩ hθ_lt
  unfold chebyshevNode; linarith

/-- The shifted first-kind Chebyshev collocation nodes are pairwise distinct (`Injective`),
instantiating all Lagrange interpolation and quadrature hypotheses of the collocation scheme. -/
theorem injective_chebyshevNode (N : ℕ) : Function.Injective (chebyshevNode N) :=
  (strictMono_chebyshevNode N).injective

/-- Spacetime $L^\infty([0, T_f]; L^1([0, 1])^n)$ norm
$\|f\| = \sup_{t \in [0, T_f]} \sum_{i=1}^n \int_0^1 |f_i(t, u)|\,du$. -/
noncomputable def kineticSpacetimeNorm {n : ℕ} (Tf : ℝ) (f : ℝ → Fin n → ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ ∑ i : Fin n, ∫ u in Set.Icc (0 : ℝ) 1, |f t i u|) '' Set.Icc 0 Tf)

theorem kineticSpacetimeNorm_def {n : ℕ} (Tf : ℝ) (f : ℝ → Fin n → ℝ → ℝ) :
    kineticSpacetimeNorm Tf f =
      sSup ((fun t ↦ ∑ i : Fin n, ∫ u in Set.Icc (0 : ℝ) 1, |f t i u|) '' Set.Icc 0 Tf) := by rfl

/-- Self-convergence metric $\|f^{2N} - f^N\|$ measuring mesh-refinement discrepancies on
$[0, T_f] \times [0, 1]^n$. -/
noncomputable def selfConvergenceMetric {n : ℕ} (Tf : ℝ) (f g : ℝ → Fin n → ℝ → ℝ) : ℝ :=
  kineticSpacetimeNorm Tf (fun t i u ↦ f t i u - g t i u)

theorem selfConvergenceMetric_def {n : ℕ} (Tf : ℝ) (f g : ℝ → Fin n → ℝ → ℝ) :
    selfConvergenceMetric Tf f g = kineticSpacetimeNorm Tf (fun t i u ↦ f t i u - g t i u) := by rfl

/-- Non-negativity of `kineticSpacetimeNorm`. -/
theorem kineticSpacetimeNorm_nonneg {n : ℕ} (Tf : ℝ) (f : ℝ → Fin n → ℝ → ℝ) :
    0 ≤ kineticSpacetimeNorm Tf f := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

/-- Zero-difference vanishing of `selfConvergenceMetric` on $[0, T_f]$ ($0 \le T_f$). -/
@[simp]
theorem selfConvergenceMetric_self {n : ℕ} {Tf : ℝ} (hTf : 0 ≤ Tf) (f : ℝ → Fin n → ℝ → ℝ) :
    selfConvergenceMetric Tf f f = 0 := by
  unfold selfConvergenceMetric kineticSpacetimeNorm
  simp only [sub_self, abs_zero, integral_zero, Finset.sum_const_zero]
  rw [(Set.nonempty_Icc.mpr hTf).image_const, csSup_singleton]

/-- Non-negativity of `selfConvergenceMetric`. -/
theorem selfConvergenceMetric_nonneg {n : ℕ} (Tf : ℝ) (f g : ℝ → Fin n → ℝ → ℝ) :
    0 ≤ selfConvergenceMetric Tf f g :=
  kineticSpacetimeNorm_nonneg Tf _

/-- Symmetry of `selfConvergenceMetric`. -/
theorem selfConvergenceMetric_comm {n : ℕ} (Tf : ℝ) (f g : ℝ → Fin n → ℝ → ℝ) :
    selfConvergenceMetric Tf f g = selfConvergenceMetric Tf g f := by
  unfold selfConvergenceMetric kineticSpacetimeNorm; congr 1; ext y; simp only [Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by simp_rw [abs_sub_comm]

/-- Triangle inequality for `selfConvergenceMetric` on $[0, T_f]$ ($0 \le T_f$). -/
theorem selfConvergenceMetric_triangle {n : ℕ} {Tf : ℝ} (hTf : 0 ≤ Tf)
    {f g h : ℝ → Fin n → ℝ → ℝ}
    (hfg_int : ∀ t ∈ Set.Icc 0 Tf, ∀ i, IntegrableOn (fun u ↦ f t i u - g t i u) (Set.Icc 0 1))
    (hgh_int : ∀ t ∈ Set.Icc 0 Tf, ∀ i, IntegrableOn (fun u ↦ g t i u - h t i u) (Set.Icc 0 1))
    (hfg_bdd : BddAbove
      ((fun t ↦ ∑ i : Fin n, ∫ u in Set.Icc (0 : ℝ) 1, |f t i u - g t i u|) '' Set.Icc 0 Tf))
    (hgh_bdd : BddAbove
      ((fun t ↦ ∑ i : Fin n, ∫ u in Set.Icc (0 : ℝ) 1, |g t i u - h t i u|) '' Set.Icc 0 Tf)) :
    selfConvergenceMetric Tf f h ≤ selfConvergenceMetric Tf f g + selfConvergenceMetric Tf g h := by
  unfold selfConvergenceMetric kineticSpacetimeNorm
  refine csSup_le ((Set.nonempty_Icc.mpr hTf).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hpt : (∑ i : Fin n, ∫ u in Set.Icc (0 : ℝ) 1, |f t i u - h t i u|) ≤
      (∑ i : Fin n, ∫ u in Set.Icc (0 : ℝ) 1, |f t i u - g t i u|) +
        (∑ i : Fin n, ∫ u in Set.Icc (0 : ℝ) 1, |g t i u - h t i u|) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfg_abs : IntegrableOn (fun u ↦ |f t i u - g t i u|) (Set.Icc 0 1) :=
      (hfg_int t ht i).abs
    have hgh_abs : IntegrableOn (fun u ↦ |g t i u - h t i u|) (Set.Icc 0 1) :=
      (hgh_int t ht i).abs
    have hfh_abs : IntegrableOn (fun u ↦ |f t i u - h t i u|) (Set.Icc 0 1) :=
      (((hfg_int t ht i).add (hgh_int t ht i)).congr
        (ae_of_all _ fun u ↦ by dsimp; ring)).abs
    rw [← integral_add hfg_abs hgh_abs]
    exact integral_mono hfh_abs (hfg_abs.add hgh_abs) fun u ↦
      abs_sub_le (f t i u) (g t i u) (h t i u)
  exact hpt.trans (add_le_add (le_csSup hfg_bdd ⟨t, ht, rfl⟩) (le_csSup hgh_bdd ⟨t, ht, rfl⟩))

/-- Deterministic-versus-stochastic comparison metric
$D = \sup_{t \in [0, T_f]} \sum_{i=1}^n \sum_{j=1}^{N_B}
|f_i^N(t, u_j) - f_i^{M, N_B}(t, u_j)| \Delta u$. -/
noncomputable def stochasticDiffMetric {n NB : ℕ} (Tf du : ℝ) (uGrid : Fin NB → ℝ)
    (fDet fStoch : ℝ → Fin n → ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ ∑ i : Fin n, ∑ j : Fin NB, |fDet t i (uGrid j) - fStoch t i (uGrid j)| * du) ''
    Set.Icc 0 Tf)

theorem stochasticDiffMetric_def {n NB : ℕ} (Tf du : ℝ) (uGrid : Fin NB → ℝ)
    (fDet fStoch : ℝ → Fin n → ℝ → ℝ) :
    stochasticDiffMetric Tf du uGrid fDet fStoch =
      sSup ((fun t ↦
        ∑ i : Fin n, ∑ j : Fin NB, |fDet t i (uGrid j) - fStoch t i (uGrid j)| * du) ''
          Set.Icc 0 Tf) := by rfl

/-- Zero-discrepancy vanishing of `stochasticDiffMetric` on $[0, T_f]$ ($0 \le T_f$). -/
@[simp]
theorem stochasticDiffMetric_self {n NB : ℕ} {Tf : ℝ} (hTf : 0 ≤ Tf) (du : ℝ)
    (uGrid : Fin NB → ℝ) (f : ℝ → Fin n → ℝ → ℝ) :
    stochasticDiffMetric Tf du uGrid f f = 0 := by
  unfold stochasticDiffMetric
  simp only [sub_self, abs_zero, zero_mul, Finset.sum_const_zero]
  rw [(Set.nonempty_Icc.mpr hTf).image_const, csSup_singleton]

/-- Non-negativity of `stochasticDiffMetric` for $\Delta u \ge 0$. -/
theorem stochasticDiffMetric_nonneg {n NB : ℕ} (Tf : ℝ) {du : ℝ} (hdu : 0 ≤ du)
    (uGrid : Fin NB → ℝ) (fDet fStoch : ℝ → Fin n → ℝ → ℝ) :
    0 ≤ stochasticDiffMetric Tf du uGrid fDet fStoch := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hdu

/-- Symmetry of `stochasticDiffMetric`. -/
theorem stochasticDiffMetric_comm {n NB : ℕ} (Tf du : ℝ) (uGrid : Fin NB → ℝ)
    (fDet fStoch : ℝ → Fin n → ℝ → ℝ) :
    stochasticDiffMetric Tf du uGrid fDet fStoch =
      stochasticDiffMetric Tf du uGrid fStoch fDet := by
  unfold stochasticDiffMetric; congr 1; ext y; simp only [Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by simp_rw [abs_sub_comm]

/-- Triangle inequality for `stochasticDiffMetric` on $[0, T_f]$ ($0 \le T_f$, $\Delta u \ge 0$). -/
theorem stochasticDiffMetric_triangle {n NB : ℕ} {Tf du : ℝ} (hTf : 0 ≤ Tf) (hdu : 0 ≤ du)
    (uGrid : Fin NB → ℝ) {f g h : ℝ → Fin n → ℝ → ℝ}
    (hfg_bdd : BddAbove ((fun t ↦
      ∑ i : Fin n, ∑ j : Fin NB, |f t i (uGrid j) - g t i (uGrid j)| * du) '' Set.Icc 0 Tf))
    (hgh_bdd : BddAbove ((fun t ↦
      ∑ i : Fin n, ∑ j : Fin NB, |g t i (uGrid j) - h t i (uGrid j)| * du) '' Set.Icc 0 Tf)) :
    stochasticDiffMetric Tf du uGrid f h ≤
      stochasticDiffMetric Tf du uGrid f g + stochasticDiffMetric Tf du uGrid g h := by
  unfold stochasticDiffMetric
  refine csSup_le ((Set.nonempty_Icc.mpr hTf).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hpt : (∑ i : Fin n, ∑ j : Fin NB, |f t i (uGrid j) - h t i (uGrid j)| * du) ≤
      (∑ i : Fin n, ∑ j : Fin NB, |f t i (uGrid j) - g t i (uGrid j)| * du) +
        (∑ i : Fin n, ∑ j : Fin NB, |g t i (uGrid j) - h t i (uGrid j)| * du) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_sub_le (f t i (uGrid j)) (g t i (uGrid j)) (h t i (uGrid j))) hdu
  exact hpt.trans (add_le_add (le_csSup hfg_bdd ⟨t, ht, rfl⟩) (le_csSup hgh_bdd ⟨t, ht, rfl⟩))

end Papers.arxiv_2512_10027

end
