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

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2512_10027.CollocationScheme

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.ComputeDegree

/-!
# MPCM Denominator Sharpness, Tau-Leaping, and Hybrid Stochastic–Deterministic Simulation

This module establishes positive non-vanishing criteria and a smooth-data sharpness counterexample
for the Mass-Preserving Collocation Method (MPCM) correction denominator, proves integrable mean,
variance, and ensemble-averaging moment identities for `ProbabilityTheory.poissonMeasure`, and
formalizes the discrete Tau-leaping (Algorithm 2) and hybrid stochastic–deterministic (Algorithm 3)
simulation schemes from Bahid, Corona, and Rodriguez, *A Mass Preserving Numerical Scheme for
Kinetic Equations that Model Social Phenomena* (`arXiv:2512.10027v1`), all proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2512.10027».collocLossTensor_eq_const_mul_collocWeight`,
  `mpcmDenominator_eq_const_eta_mul_sq`, `mpcmDenominator_ne_zero_of_const_eta`,
  `mpcmDenominator_pos_of_pos_weights`: exact factorization of `mpcmDenominator` under constant
  encounter rates and strict positivity under positive quadrature weights.
* `Papers.«arxiv-2512.10027».denomCounterNodes`, `denomCounterCoeffs`, `denomCounterEta`,
  `denomCounterKernel`, `collocWeight_denomCounter`, `reconstructDensity_denomCounter`,
  `mpcmDenominator_denomCounter_eq_zero`, `mpcmNumerator_denomCounter_eq_eleven_fifths`,
  `no_correctionFactor_preserves_mass_at_denomCounter`: smooth-data quadratic Lagrange collocation
  instance ($n = 1, N = 2$ on $[0, 1]$) where `mpcmDenominator = 0` while `mpcmNumerator = 11 / 5`,
  proving that the non-vanishing hypothesis in MPCM mass conservation is strictly necessary.
* `Papers.«arxiv-2512.10027».integrable_natCast_poissonMeasure`,
  `integral_natCast_poissonMeasure`, `integrable_sq_sub_poissonMeasure`,
  `integral_sq_sub_poissonMeasure`, `variance_natCast_poissonMeasure`,
  `variance_ensembleMean_poissonMeasure_pi`: integrable mean, centered second moment, variance, and
  $\mathrm{Var}(\frac{1}{M}\sum_{m=1}^M X_m) = \frac{r}{M}$ ensemble scaling for `poissonMeasure`.
* `Papers.«arxiv-2512.10027».BinState`, `totalBinParticles`, `tauLeapPropensity`,
  `tauLeapChannelDelta`, `tauLeapStep`, `totalBinParticles_tauLeapStep`,
  `integral_tauLeapChannelDelta_div_tau`: Algorithm 2 state updates, pathwise exact particle
  conservation for arbitrary reaction counts, and expected-drift consistency under Poisson sampling.
* `Papers.«arxiv-2512.10027».isDeterministicRegime`, `hybridPairLambda`, `hybridLoss`,
  `hybridGain`, `hybridStep`, `sum_hybridStep_mul_du_eq_of_all_deterministic`,
  `hybridStep_at_poissonMean_indep_theta`, `sum_hybridStep_at_poissonMean_mul_du`: Algorithm 3
  hybrid updates, high-density deterministic mass conservation, threshold invariance at the Poisson
  mean, and exact mean mass conservation across arbitrary cutoff thresholds $\theta \in \mathbb{R}$.

## Source correspondence

* Section 4.2 (Equation (7), Proposition 2): `mpcmDenominator_eq_const_eta_mul_sq`,
  `mpcmDenominator_pos_of_pos_weights`, `mpcmDenominator_denomCounter_eq_zero`,
  `no_correctionFactor_preserves_mass_at_denomCounter`.
* Section 5.2 and Appendix E (Algorithm 2):
  `integrable_natCast_poissonMeasure`, `integral_natCast_poissonMeasure`,
  `variance_ensembleMean_poissonMeasure_pi`, `tauLeapPropensity`, `tauLeapChannelDelta`,
  `tauLeapStep`, `totalBinParticles_tauLeapStep`, `integral_tauLeapChannelDelta_div_tau`.
* Section 5.2 and Appendix F (Algorithm 3): `isDeterministicRegime`,
  `hybridPairLambda`, `hybridLoss`, `hybridGain`, `hybridStep`,
  `sum_hybridStep_mul_du_eq_of_all_deterministic`, `hybridStep_at_poissonMean_indep_theta`,
  `sum_hybridStep_at_poissonMean_mul_du`.

## Regularity and Domain Notes

* Section 4.2, Proposition 2 and Equation (7): dividing by the discrete outflow denominator
  $B = \sum_{i,j} a_{ij} w_{ij} \sum_{l,q} M_{ijlq} a_{lq}$ requires $B \neq 0$. Although the text
  notes that singularities are avoided whenever interactions are present, high-order Lagrange basis
  weights can be negative (`collocWeight_denomCounter` gives $w_2 = -1/6$ for $N = 2$ on
  $\{0, 3/4, 1\}$), allowing $B = 0$ with $A = 11 / 5 \neq 0$ even for smooth non-negative
  unit-mass initial data and smooth strictly positive encounter rates (`1 ≤ η ≤ 19`). Both constant
  encounter rates (`mpcmDenominator_ne_zero_of_const_eta`) and positive quadrature weights
  (`mpcmDenominator_pos_of_pos_weights`) rule out this cancellation.
-/

public section

namespace Papers.arxiv_2512_10027

open MeasureTheory ProbabilityTheory Polynomial
open scoped Finset NNReal Nat

/-! ### Section 4.2: Non-vanishing criteria for the MPCM outflow denominator -/

/-- Under a spatially constant encounter rate $\eta_{il}(x, y) = \eta_0$ on $D_i \times D_l$, the
collocation loss tensor factors as $M_{ijlq} = \eta_0 w_{lq}$. -/
theorem collocLossTensor_eq_const_mul_collocWeight {n N : ℕ} {D : Fin n → Set ℝ}
    (hD : ∀ l, MeasurableSet (D l)) {nodes : Fin n → Fin (N + 1) → ℝ}
    (hnodes : ∀ i j, nodes i j ∈ D i) {η : Fin n → Fin n → ℝ → ℝ → ℝ} {η₀ : ℝ}
    (hη : ∀ i l, ∀ x ∈ D i, ∀ y ∈ D l, η i l x y = η₀)
    (i : Fin n) (j : Fin (N + 1)) (l : Fin n) (q : Fin (N + 1)) :
    collocLossTensor D nodes η i j l q = η₀ * collocWeight D nodes l q := by
  rw [collocLossTensor_def, collocWeight_def, ← integral_const_mul]
  exact setIntegral_congr_fun (hD l) fun y hy ↦ by rw [hη i l (nodes i j) (hnodes i j) y hy]

/-- Under a constant encounter rate $\eta_{il}(x, y) = \eta_0$ on $D_i \times D_l$, the MPCM
denominator equals $\eta_0 \mathcal{M}(\{a\})^2$ without any sign restriction on the weights. -/
theorem mpcmDenominator_eq_const_eta_mul_sq {n N : ℕ} {D : Fin n → Set ℝ}
    (hD : ∀ l, MeasurableSet (D l)) {nodes : Fin n → Fin (N + 1) → ℝ}
    (hnodes : ∀ i j, nodes i j ∈ D i) {η : Fin n → Fin n → ℝ → ℝ → ℝ} {η₀ : ℝ}
    (hη : ∀ i l, ∀ x ∈ D i, ∀ y ∈ D l, η i l x y = η₀)
    (a : Fin n → Fin (N + 1) → ℝ) :
    mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a =
      η₀ * discreteMass (collocWeight D nodes) a ^ 2 := by
  rw [mpcmDenominator_def, discreteMass_def]
  have hout : ∀ i j, collocOutflowRate (collocLossTensor D nodes η) a i j =
      η₀ * ∑ l : Fin n, ∑ q : Fin (N + 1), a l q * collocWeight D nodes l q := fun i j ↦ by
    rw [collocOutflowRate_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [collocLossTensor_eq_const_mul_collocWeight hD hnodes hη i j l q]
    ring
  simp_rw [hout, ← Finset.sum_mul]
  ring

/-- Constant-rate non-vanishing criterion: when $\eta_{il} = \eta_0 \neq 0$ on $D_i \times D_l$ and
the discrete mass $\mathcal{M}(\{a\})$ is non-zero, `mpcmDenominator` is non-zero. -/
theorem mpcmDenominator_ne_zero_of_const_eta {n N : ℕ} {D : Fin n → Set ℝ}
    (hD : ∀ l, MeasurableSet (D l)) {nodes : Fin n → Fin (N + 1) → ℝ}
    (hnodes : ∀ i j, nodes i j ∈ D i) {η : Fin n → Fin n → ℝ → ℝ → ℝ} {η₀ : ℝ}
    (hη : ∀ i l, ∀ x ∈ D i, ∀ y ∈ D l, η i l x y = η₀) {a : Fin n → Fin (N + 1) → ℝ}
    (hη₀ : η₀ ≠ 0) (hmass : discreteMass (collocWeight D nodes) a ≠ 0) :
    mpcmDenominator (collocLossTensor D nodes η) (collocWeight D nodes) a ≠ 0 := by
  rw [mpcmDenominator_eq_const_eta_mul_sq hD hnodes hη a]
  exact mul_ne_zero hη₀ (pow_ne_zero 2 hmass)

/-- Interval specialization of `mpcmDenominator_ne_zero_of_const_eta` on
$D_i = [\mathrm{lo}_i, \mathrm{hi}_i]$. -/
theorem mpcmDenominator_Icc_ne_zero_of_const_eta {n N : ℕ} (lo hi : Fin n → ℝ)
    {nodes : Fin n → Fin (N + 1) → ℝ}
    (hnodes : ∀ i j, nodes i j ∈ Set.Icc (lo i) (hi i))
    {η : Fin n → Fin n → ℝ → ℝ → ℝ} {η₀ : ℝ}
    (hη : ∀ i l, ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), η i l x y = η₀)
    {a : Fin n → Fin (N + 1) → ℝ} (hη₀ : η₀ ≠ 0)
    (hmass : discreteMass (collocWeight (fun i ↦ Set.Icc (lo i) (hi i)) nodes) a ≠ 0) :
    mpcmDenominator (collocLossTensor (fun i ↦ Set.Icc (lo i) (hi i)) nodes η)
      (collocWeight (fun i ↦ Set.Icc (lo i) (hi i)) nodes) a ≠ 0 :=
  mpcmDenominator_ne_zero_of_const_eta (fun _ ↦ measurableSet_Icc) hnodes hη hη₀ hmass

/-- Positive-weight non-vanishing criterion: when all quadrature weights $w_{ij}$ are strictly
positive, nodal values $a_{ij}$ and loss entries $M_{ijlq}$ are non-negative, and at least one
interacting pair $(i_0, j_0), (l_0, q_0)$ has strictly positive nodal values and loss entry,
`mpcmDenominator` is strictly positive. -/
theorem mpcmDenominator_pos_of_pos_weights {n N : ℕ} {M : LossTensor n N}
    {w a : Fin n → Fin (N + 1) → ℝ} (hw : ∀ i j, 0 < w i j) (ha : ∀ i j, 0 ≤ a i j)
    (hM : ∀ i j l q, 0 ≤ M i j l q) {i₀ l₀ : Fin n} {j₀ q₀ : Fin (N + 1)}
    (hai₀ : 0 < a i₀ j₀) (hal₀ : 0 < a l₀ q₀) (hM₀ : 0 < M i₀ j₀ l₀ q₀) :
    0 < mpcmDenominator M w a := by
  rw [mpcmDenominator_def]
  have hout_nonneg : ∀ i j, 0 ≤ collocOutflowRate M a i j := fun i j ↦ by
    rw [collocOutflowRate_def]
    exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg (hM i j l q) (ha l q)
  have hout_pos : 0 < collocOutflowRate M a i₀ j₀ := by
    rw [collocOutflowRate_def]
    refine Finset.sum_pos' (fun l _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg (hM i₀ j₀ l q)
      (ha l q)) ⟨l₀, Finset.mem_univ l₀, ?_⟩
    exact Finset.sum_pos' (fun q _ ↦ mul_nonneg (hM i₀ j₀ l₀ q) (ha l₀ q))
      ⟨q₀, Finset.mem_univ q₀, mul_pos hM₀ hal₀⟩
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (ha i j) (hw i j).le) (hout_nonneg i j)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg (ha i₀ j) (hw i₀ j).le)
    (hout_nonneg i₀ j)) ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos hai₀ (hw i₀ j₀)) hout_pos⟩

/-- Non-vanishing corollary of `mpcmDenominator_pos_of_pos_weights`. -/
theorem mpcmDenominator_ne_zero_of_pos_weights {n N : ℕ} {M : LossTensor n N}
    {w a : Fin n → Fin (N + 1) → ℝ} (hw : ∀ i j, 0 < w i j) (ha : ∀ i j, 0 ≤ a i j)
    (hM : ∀ i j l q, 0 ≤ M i j l q) {i₀ l₀ : Fin n} {j₀ q₀ : Fin (N + 1)}
    (hai₀ : 0 < a i₀ j₀) (hal₀ : 0 < a l₀ q₀) (hM₀ : 0 < M i₀ j₀ l₀ q₀) :
    mpcmDenominator M w a ≠ 0 :=
  (mpcmDenominator_pos_of_pos_weights hw ha hM hai₀ hal₀ hM₀).ne'

/-! ### Section 4.2: Smooth-data counterexample to unconditional `mpcmDenominator ≠ 0` -/

/-- Single-subsystem microstate domain $D_0 = [0, 1]$ for the quadratic denominator counterexample.
-/
def denomCounterDomain : Fin 1 → Set ℝ :=
  fun _ ↦ Set.Icc 0 1

/-- Unfolding equation for `denomCounterDomain`. -/
theorem denomCounterDomain_def :
    denomCounterDomain = fun _ ↦ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Strictly increasing quadratic collocation nodes $(x_0, x_1, x_2) = (0, 3/4, 1)$ in $[0, 1]$. -/
noncomputable def denomCounterNodes : Fin 1 → Fin 3 → ℝ :=
  fun _ ↦ ![0, 3 / 4, 1]

/-- Unfolding equation for `denomCounterNodes`. -/
theorem denomCounterNodes_def :
    denomCounterNodes = fun _ ↦ ![0, 3 / 4, 1] := by
  rfl

/-- Nodal samples $(0, 27/16, 3)$ of the smooth unit-mass probability density $f_0(u) = 3 u^2$ at
`denomCounterNodes`. -/
noncomputable def denomCounterCoeffs : Fin 1 → Fin 3 → ℝ :=
  fun _ ↦ ![0, 27 / 16, 3]

/-- Unfolding equation for `denomCounterCoeffs`. -/
theorem denomCounterCoeffs_def :
    denomCounterCoeffs = fun _ ↦ ![0, 27 / 16, 3] := by
  rfl

/-- Smooth strictly positive bounded encounter rate $\eta(x, y) = 1 + 32 (x - 3/4)^2$ ($1 \le \eta
\le 19$ on $[0, 1]^2$). -/
noncomputable def denomCounterEta : Fin 1 → Fin 1 → ℝ → ℝ → ℝ :=
  fun _ _ x _ ↦ 1 + 32 * (x - 3 / 4) ^ 2

/-- Unfolding equation for `denomCounterEta`. -/
theorem denomCounterEta_def (i l : Fin 1) (x y : ℝ) :
    denomCounterEta i l x y = 1 + 32 * (x - 3 / 4) ^ 2 := by
  rfl

/-- Smooth positive unit-mass transition kernel $K(x, y, u) = 1$ on $[0, 1]$. -/
def denomCounterKernel : Fin 1 → Fin 1 → Fin 1 → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ _ _ _ ↦ 1

/-- Unfolding equation for `denomCounterKernel`. -/
theorem denomCounterKernel_def (h k i : Fin 1) (x y u : ℝ) :
    denomCounterKernel h k i x y u = 1 := by
  rfl

private theorem setIntegral_quartic_Icc_zero_one (a b c d e : ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, (a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e) =
      a / 5 + b / 4 + c / 3 + d / 2 + e := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun x : ℝ ↦ a / 5 * x ^ 5 + b / 4 * x ^ 4 + c / 3 * x ^ 3 + d / 2 * x ^ 2 + e * x)
        (a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e) u := fun u _ ↦ by
    have h := (((((hasDerivAt_pow 5 u).const_mul (a / 5)).fun_add
      ((hasDerivAt_pow 4 u).const_mul (b / 4))).fun_add
      ((hasDerivAt_pow 3 u).const_mul (c / 3))).fun_add
      ((hasDerivAt_pow 2 u).const_mul (d / 2))).fun_add
      ((hasDerivAt_id' u).const_mul e)
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦
      a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e).intervalIntegrable 0 1)]
  norm_num

/-- Strict monotonicity of `denomCounterNodes 0` on `Fin 3`. -/
theorem strictMono_denomCounterNodes : StrictMono (denomCounterNodes 0) := by
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp_all [denomCounterNodes]; norm_num

/-- Injectivity of `denomCounterNodes 0`. -/
theorem injective_denomCounterNodes : Function.Injective (denomCounterNodes 0) :=
  strictMono_denomCounterNodes.injective

/-- Every node in `denomCounterNodes 0` lies in $[0, 1]$. -/
theorem denomCounterNodes_mem_Icc (j : Fin 3) :
    denomCounterNodes 0 j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> simp [denomCounterNodes]; norm_num

/-- On $[0, 1]^2$, `denomCounterEta` satisfies the uniform positive bounds $1 \le \eta(x, y) \le
19$. -/
theorem denomCounterEta_bounds {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ denomCounterEta 0 0 x y ∧ denomCounterEta 0 0 x y ≤ 19 := by
  rw [denomCounterEta_def]
  exact ⟨by nlinarith [sq_nonneg (x - 3 / 4)], by nlinarith [hx.1, hx.2]⟩

/-- Unit-mass normalization $\int_0^1 K(x, y, u)\,du = 1$ for `denomCounterKernel`. -/
theorem integral_denomCounterKernel_eq_one (x y : ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, denomCounterKernel 0 0 0 x y u = 1 := by
  have heq : (fun u : ℝ ↦ denomCounterKernel 0 0 0 x y u) =
      fun u ↦ 0 * u ^ 4 + 0 * u ^ 3 + 0 * u ^ 2 + 0 * u + 1 := by
    ext u; simp [denomCounterKernel]
  rw [heq, setIntegral_quartic_Icc_zero_one]
  norm_num

/-- Exact quadrature weights $(w_0, w_1, w_2) = (5/18, 8/9, -1/6)$ of `denomCounterNodes` on
$[0, 1]$, exhibiting the negative weight $w_2 = -1/6$ of quadratic Lagrange collocation. -/
theorem collocWeight_denomCounter :
    collocWeight denomCounterDomain denomCounterNodes 0 = ![5 / 18, 8 / 9, -1 / 6] := by
  have hquad : ∀ P : Polynomial ℝ, P.degree < (3 : ℕ) →
      P.eval 0 * collocWeight denomCounterDomain denomCounterNodes 0 0 +
        P.eval (3 / 4) * collocWeight denomCounterDomain denomCounterNodes 0 1 +
        P.eval 1 * collocWeight denomCounterDomain denomCounterNodes 0 2 =
        ∫ u in Set.Icc (0 : ℝ) 1, P.eval u := fun P hdeg ↦ by
    have h := sum_eval_mul_collocWeight_eq_integral_of_isCompact (D := denomCounterDomain)
      (nodes := denomCounterNodes) (i := 0) isCompact_Icc injective_denomCounterNodes hdeg
    simpa [denomCounterDomain, denomCounterNodes, Fin.sum_univ_three, add_assoc] using h
  have hw0 : collocWeight denomCounterDomain denomCounterNodes 0 0 = 5 / 18 := by
    have h0 := hquad (Polynomial.C (4 / 3 : ℝ) * Polynomial.X ^ 2 -
      Polynomial.C (7 / 3 : ℝ) * Polynomial.X + 1) (by compute_degree!)
    have hint : (∫ u in Set.Icc (0 : ℝ) 1, (4 / 3 * u ^ 2 - 7 / 3 * u + 1)) = 5 / 18 := by
      have heq : (fun u : ℝ ↦ 4 / 3 * u ^ 2 - 7 / 3 * u + 1) =
          fun u ↦ 0 * u ^ 4 + 0 * u ^ 3 + (4 / 3) * u ^ 2 + (-7 / 3) * u + 1 := by ext u; ring
      rw [heq, setIntegral_quartic_Icc_zero_one]; norm_num
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at h0
    linarith
  have hw1 : collocWeight denomCounterDomain denomCounterNodes 0 1 = 8 / 9 := by
    have h1 := hquad (Polynomial.C (-16 / 3 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (16 / 3 : ℝ) * Polynomial.X) (by compute_degree!)
    have hint : (∫ u in Set.Icc (0 : ℝ) 1, (-16 / 3 * u ^ 2 + 16 / 3 * u)) = 8 / 9 := by
      have heq : (fun u : ℝ ↦ -16 / 3 * u ^ 2 + 16 / 3 * u) =
          fun u ↦ 0 * u ^ 4 + 0 * u ^ 3 + (-16 / 3) * u ^ 2 + (16 / 3) * u + 0 := by ext u; ring
      rw [heq, setIntegral_quartic_Icc_zero_one]; norm_num
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] at h1
    linarith
  have hw2 : collocWeight denomCounterDomain denomCounterNodes 0 2 = -1 / 6 := by
    have h2 := hquad (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 -
      Polynomial.C (3 : ℝ) * Polynomial.X) (by compute_degree!)
    have hint : (∫ u in Set.Icc (0 : ℝ) 1, (4 * u ^ 2 - 3 * u)) = -1 / 6 := by
      have heq : (fun u : ℝ ↦ 4 * u ^ 2 - 3 * u) =
          fun u ↦ 0 * u ^ 4 + 0 * u ^ 3 + 4 * u ^ 2 + (-3) * u + 0 := by ext u; ring
      rw [heq, setIntegral_quartic_Icc_zero_one]; norm_num
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] at h2
    linarith
  ext j
  fin_cases j
  · exact hw0
  · exact hw1
  · exact hw2

/-- The reconstructed polynomial density for `(denomCounterNodes, denomCounterCoeffs)` equals
$3 u^2$ everywhere on $\mathbb{R}$. -/
theorem reconstructDensity_denomCounter (u : ℝ) :
    reconstructDensity denomCounterNodes denomCounterCoeffs 0 u = 3 * u ^ 2 := by
  have hdeg : (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2).degree <
      ↑(#(Finset.univ : Finset (Fin 3))) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (by compute_degree! : (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2).degree < ↑(3 : ℕ))
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := denomCounterNodes 0)
    injective_denomCounterNodes.injOn hdeg
  have hval : (fun j : Fin 3 ↦
      (Polynomial.C (3 : ℝ) * Polynomial.X ^ 2).eval (denomCounterNodes 0 j)) =
      denomCounterCoeffs 0 := by
    ext j; fin_cases j <;> simp [denomCounterNodes, denomCounterCoeffs]; norm_num
  rw [reconstructDensity_eq_eval_reconstructPoly, reconstructPoly_def, ← hval, ← hinterp]
  simp

/-- Non-negativity of the reconstructed counterexample density $3 u^2 \ge 0$ for all $u \in
\mathbb{R}$ (and in particular on $[0, 1]$). -/
theorem reconstructDensity_denomCounter_nonneg (u : ℝ) :
    0 ≤ reconstructDensity denomCounterNodes denomCounterCoeffs 0 u := by
  rw [reconstructDensity_denomCounter]
  positivity

/-- Unit continuous mass $\int_0^1 f_0(u)\,du = 1$ for `reconstructDensity` at
`denomCounterCoeffs`. -/
theorem integral_reconstructDensity_denomCounter :
    (∫ u in Set.Icc (0 : ℝ) 1,
      reconstructDensity denomCounterNodes denomCounterCoeffs 0 u) = 1 := by
  have heq : (fun u : ℝ ↦ reconstructDensity denomCounterNodes denomCounterCoeffs 0 u) =
      fun u ↦ 0 * u ^ 4 + 0 * u ^ 3 + 3 * u ^ 2 + 0 * u + 0 := by
    ext u; rw [reconstructDensity_denomCounter]; ring
  rw [heq, setIntegral_quartic_Icc_zero_one]
  norm_num

/-- Unit discrete mass $\mathcal{M}(\{a\}) = 1$ for `(denomCounterNodes, denomCounterCoeffs)`. -/
theorem discreteMass_denomCounter :
    discreteMass (collocWeight denomCounterDomain denomCounterNodes) denomCounterCoeffs = 1 := by
  rw [discreteMass_def, Fin.sum_univ_one, Fin.sum_univ_three, collocWeight_denomCounter,
    denomCounterCoeffs]
  norm_num

/-- Vanishing MPCM denominator $B = 0$ on the smooth positive unit-mass counterexample data. -/
theorem mpcmDenominator_denomCounter_eq_zero :
    mpcmDenominator (collocLossTensor denomCounterDomain denomCounterNodes denomCounterEta)
      (collocWeight denomCounterDomain denomCounterNodes) denomCounterCoeffs = 0 := by
  have hloss : ∀ j q : Fin 3,
      collocLossTensor denomCounterDomain denomCounterNodes denomCounterEta 0 j 0 q =
        (1 + 32 * (denomCounterNodes 0 j - 3 / 4) ^ 2) *
          collocWeight denomCounterDomain denomCounterNodes 0 q := fun j q ↦ by
    rw [collocLossTensor_def, collocWeight_def, ← integral_const_mul]
    rfl
  have hwq : ∑ q : Fin 3,
      collocWeight denomCounterDomain denomCounterNodes 0 q * denomCounterCoeffs 0 q = 1 := by
    rw [Fin.sum_univ_three, collocWeight_denomCounter, denomCounterCoeffs]
    norm_num
  have hout : ∀ j : Fin 3,
      collocOutflowRate (collocLossTensor denomCounterDomain denomCounterNodes denomCounterEta)
        denomCounterCoeffs 0 j = 1 + 32 * (denomCounterNodes 0 j - 3 / 4) ^ 2 := fun j ↦ by
    rw [collocOutflowRate_def, Fin.sum_univ_one]
    simp_rw [hloss j, mul_assoc, ← Finset.mul_sum, hwq, mul_one]
  rw [mpcmDenominator_def, Fin.sum_univ_one]
  simp_rw [hout]
  rw [Fin.sum_univ_three, collocWeight_denomCounter, denomCounterCoeffs, denomCounterNodes]
  norm_num

/-- Strictly positive MPCM numerator $A = 11 / 5$ on the smooth counterexample data. -/
theorem mpcmNumerator_denomCounter_eq_eleven_fifths :
    mpcmNumerator
      (collocGainTensor denomCounterDomain denomCounterNodes denomCounterEta denomCounterKernel)
      (collocWeight denomCounterDomain denomCounterNodes) denomCounterCoeffs = 11 / 5 := by
  let T := collocGainTensor denomCounterDomain denomCounterNodes denomCounterEta denomCounterKernel
  let w := collocWeight denomCounterDomain denomCounterNodes
  have hwq : ∑ q : Fin 3, w 0 q * denomCounterCoeffs 0 q = 1 := by
    dsimp only [w]; rw [Fin.sum_univ_three, collocWeight_denomCounter, denomCounterCoeffs]; norm_num
  have hgain : ∀ j p q : Fin 3, T 0 0 0 j p q = w 0 q *
      ∫ x in Set.Icc (0 : ℝ) 1,
        (1 + 32 * (x - 3 / 4) ^ 2) * (collocBasis denomCounterNodes 0 p).eval x := fun j p q ↦ by
    dsimp only [T, w]
    rw [collocGainTensor_def, collocWeight_def]
    simp only [denomCounterDomain, denomCounterEta, denomCounterKernel, mul_one]
    have hinner : ∀ x : ℝ,
        (∫ y in Set.Icc (0 : ℝ) 1,
          (1 + 32 * (x - 3 / 4) ^ 2) * (collocBasis denomCounterNodes 0 p).eval x *
            (collocBasis denomCounterNodes 0 q).eval y) =
          ((1 + 32 * (x - 3 / 4) ^ 2) * (collocBasis denomCounterNodes 0 p).eval x) *
            ∫ y in Set.Icc (0 : ℝ) 1, (collocBasis denomCounterNodes 0 q).eval y :=
      fun x ↦ integral_const_mul _ _
    simp_rw [hinner]
    rw [integral_mul_const, mul_comm]
  have hinflow : ∀ j : Fin 3, collocInflow T denomCounterCoeffs 0 j = 11 / 5 := fun j ↦ by
    rw [collocInflow_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp_rw [hgain j]
    have hq_sum : ∀ p : Fin 3,
        (∑ q : Fin 3, (w 0 q * ∫ x in Set.Icc (0 : ℝ) 1,
            (1 + 32 * (x - 3 / 4) ^ 2) * (collocBasis denomCounterNodes 0 p).eval x) *
          denomCounterCoeffs 0 p * denomCounterCoeffs 0 q) =
          ∫ x in Set.Icc (0 : ℝ) 1, (1 + 32 * (x - 3 / 4) ^ 2) *
            (denomCounterCoeffs 0 p * (collocBasis denomCounterNodes 0 p).eval x) := fun p ↦ by
      have hpull :
          (∑ q : Fin 3, (w 0 q * ∫ x in Set.Icc (0 : ℝ) 1,
              (1 + 32 * (x - 3 / 4) ^ 2) * (collocBasis denomCounterNodes 0 p).eval x) *
            denomCounterCoeffs 0 p * denomCounterCoeffs 0 q) =
          (∑ q : Fin 3, w 0 q * denomCounterCoeffs 0 q) *
            (denomCounterCoeffs 0 p * ∫ x in Set.Icc (0 : ℝ) 1,
              (1 + 32 * (x - 3 / 4) ^ 2) * (collocBasis denomCounterNodes 0 p).eval x) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hpull, hwq, one_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by ring
    simp_rw [hq_sum]
    have hint_p : ∀ p : Fin 3, IntegrableOn
        (fun x : ℝ ↦ (1 + 32 * (x - 3 / 4) ^ 2) *
          (denomCounterCoeffs 0 p * (collocBasis denomCounterNodes 0 p).eval x))
        (Set.Icc 0 1) := fun p ↦
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 + 32 * (x - 3 / 4) ^ 2).mul
        (continuous_const.mul (collocBasis denomCounterNodes 0 p).continuous)).continuousOn
        |>.integrableOn_compact isCompact_Icc
    rw [← integral_finsetSum _ fun p _ ↦ hint_p p]
    have hpoly : (fun x : ℝ ↦ ∑ p : Fin 3, (1 + 32 * (x - 3 / 4) ^ 2) *
        (denomCounterCoeffs 0 p * (collocBasis denomCounterNodes 0 p).eval x)) =
        fun x ↦ 96 * x ^ 4 + (-144) * x ^ 3 + 57 * x ^ 2 + 0 * x + 0 := by
      ext x; rw [← Finset.mul_sum, ← reconstructDensity_def, reconstructDensity_denomCounter]; ring
    rw [hpoly, setIntegral_quartic_Icc_zero_one]
    norm_num
  dsimp only [T] at hinflow
  rw [mpcmNumerator_def, Fin.sum_univ_one]
  simp_rw [hinflow, ← Finset.sum_mul]
  rw [Fin.sum_univ_three, collocWeight_denomCounter]
  norm_num

/-- Regardless of the real scalar `C_val` substituted for the MPCM correction factor $C(\{a\})$, the
weighted discrete mass rate at `denomCounterCoeffs` equals $11 / 5$. -/
theorem sum_correctedRHS_denomCounter_eq_eleven_fifths (C_val : ℝ) :
    ∑ i : Fin 1, ∑ j : Fin 3,
      (collocInflow
          (collocGainTensor denomCounterDomain denomCounterNodes denomCounterEta denomCounterKernel)
          denomCounterCoeffs i j -
        C_val * denomCounterCoeffs i j *
          collocOutflowRate
            (collocLossTensor denomCounterDomain denomCounterNodes denomCounterEta)
            denomCounterCoeffs i j) *
        collocWeight denomCounterDomain denomCounterNodes i j = 11 / 5 := by
  set T := collocGainTensor denomCounterDomain denomCounterNodes denomCounterEta denomCounterKernel
  set M := collocLossTensor denomCounterDomain denomCounterNodes denomCounterEta
  set w := collocWeight denomCounterDomain denomCounterNodes
  have hrew : (∑ i : Fin 1, ∑ j : Fin 3,
      (collocInflow T denomCounterCoeffs i j -
        C_val * denomCounterCoeffs i j * collocOutflowRate M denomCounterCoeffs i j) * w i j) =
      mpcmNumerator T w denomCounterCoeffs - C_val * mpcmDenominator M w denomCounterCoeffs := by
    rw [mpcmNumerator_def, mpcmDenominator_def]
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, mpcmNumerator_denomCounter_eq_eleven_fifths, mpcmDenominator_denomCounter_eq_zero]
  norm_num

/-- Sharpness of `mpcmDenominator ≠ 0`: at `denomCounterCoeffs`, no real scalar `C_val` (including
Lean's `/ 0 = 0` evaluation of `mpcmCorrectionFactor`) yields zero discrete mass derivative. -/
theorem no_correctionFactor_preserves_mass_at_denomCounter :
    ¬ ∃ C_val : ℝ,
      ∑ i : Fin 1, ∑ j : Fin 3,
        (collocInflow
            (collocGainTensor denomCounterDomain denomCounterNodes denomCounterEta
              denomCounterKernel)
            denomCounterCoeffs i j -
          C_val * denomCounterCoeffs i j *
            collocOutflowRate
              (collocLossTensor denomCounterDomain denomCounterNodes denomCounterEta)
              denomCounterCoeffs i j) *
          collocWeight denomCounterDomain denomCounterNodes i j = 0 := by
  rintro ⟨C_val, h0⟩
  rw [sum_correctedRHS_denomCounter_eq_eleven_fifths C_val] at h0
  norm_num at h0

/-- At `denomCounterCoeffs`, the totalized `mpcmRHS` vector field fails discrete mass cancellation
(`11 / 5 ≠ 0`), confirming that `mpcmDenominator ≠ 0` cannot be omitted in
`sum_mpcmRHS_mul_weight_eq_zero`. -/
theorem sum_mpcmRHS_denomCounter_ne_zero :
    ∑ i : Fin 1, ∑ j : Fin 3,
      mpcmRHS
        (collocGainTensor denomCounterDomain denomCounterNodes denomCounterEta denomCounterKernel)
        (collocLossTensor denomCounterDomain denomCounterNodes denomCounterEta)
        (collocWeight denomCounterDomain denomCounterNodes) denomCounterCoeffs i j *
        collocWeight denomCounterDomain denomCounterNodes i j ≠ 0 := by
  simp_rw [mpcmRHS_def]
  rw [sum_correctedRHS_denomCounter_eq_eleven_fifths]
  norm_num

/-! ### Section 5.2 & Appendix E: Poisson moments, ensemble variance, and Tau-leaping -/

private theorem hasSum_mul_natCast_poissonMeasure (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / (k)! * (k : ℝ)) (r : ℝ) := by
  let g : ℕ → ℝ := fun k ↦ Real.exp (-r) * (r : ℝ) ^ k / (k)! * (k : ℝ)
  have hshift : (fun n : ℕ ↦ g (n + 1)) =
      fun n ↦ (r : ℝ) * (Real.exp (-r) * (r : ℝ) ^ n / (n)!) := by
    ext n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [g, Nat.factorial_succ, pow_succ, Nat.cast_mul]
    field_simp [hn1]
  have hsum1 : ∑ i ∈ Finset.range 1, g i = 0 := by simp [g]
  have h1 : HasSum (fun n : ℕ ↦ g (n + 1)) ((r : ℝ) - ∑ i ∈ Finset.range 1, g i) := by
    rw [hshift, hsum1, sub_zero]
    simpa using (ProbabilityTheory.hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  exact (hasSum_nat_add_iff' 1).mp h1

private theorem hasSum_factorial_two_poissonMeasure (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / (k)! * ((k : ℝ) * ((k : ℝ) - 1)))
      ((r : ℝ) ^ 2) := by
  let g : ℕ → ℝ :=
    fun k ↦ Real.exp (-r) * (r : ℝ) ^ k / (k)! * ((k : ℝ) * ((k : ℝ) - 1))
  have hshift : (fun n : ℕ ↦ g (n + 2)) =
      fun n ↦ (r : ℝ) ^ 2 * (Real.exp (-r) * (r : ℝ) ^ n / (n)!) := by
    ext n
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [g, hsub]
    rw [show (n + 2)! = (n + 2) * ((n + 1) * n !) by
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]]
    rw [pow_add]
    push_cast
    field_simp [hn2, hn1]
  have hsum2 : ∑ i ∈ Finset.range 2, g i = 0 := by
    simp [Finset.sum_range_succ, g]
  have h2 : HasSum (fun n : ℕ ↦ g (n + 2)) ((r : ℝ) ^ 2 - ∑ i ∈ Finset.range 2, g i) := by
    rw [hshift, hsum2, sub_zero]
    simpa using (ProbabilityTheory.hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2)
  exact (hasSum_nat_add_iff' 2).mp h2

/-- The canonical cast `k ↦ (k : ℝ)` is Bochner integrable under `poissonMeasure r` for every rate
`r : ℝ≥0`. -/
theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
    (hasSum_mul_natCast_poissonMeasure r).summable

/-- Exact first moment $\mathbb{E}_{N \sim \mathrm{Po}(r)}[N] = r$ for `poissonMeasure r`. -/
theorem integral_natCast_poissonMeasure (r : ℝ≥0) :
    (∫ k : ℕ, (k : ℝ) ∂poissonMeasure r) = (r : ℝ) := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  simpa [smul_eq_mul] using (hasSum_mul_natCast_poissonMeasure r).tsum_eq

private theorem integrable_factorial_two_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) (poissonMeasure r) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  have hnonneg : ∀ k : ℕ, 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rintro (_ | n)
    · simp
    · have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      rw [hsub]
      positivity
  have heq : (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / (k)! * ‖(k : ℝ) * ((k : ℝ) - 1)‖) =
      fun k ↦ Real.exp (-r) * (r : ℝ) ^ k / (k)! * ((k : ℝ) * ((k : ℝ) - 1)) := by
    ext k; rw [Real.norm_of_nonneg (hnonneg k)]
  rw [heq]
  exact (hasSum_factorial_two_poissonMeasure r).summable

/-- The centered square `k ↦ ((k : ℝ) - r) ^ 2` is Bochner integrable under `poissonMeasure r`. -/
theorem integrable_sq_sub_poissonMeasure (r : ℝ≥0) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) (poissonMeasure r) := by
  have hdecomp : (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) + (1 - 2 * (r : ℝ)) * (k : ℝ) + (r : ℝ) ^ 2 := by
    ext k; ring
  rw [hdecomp]
  exact ((integrable_factorial_two_poissonMeasure r).add
    ((integrable_natCast_poissonMeasure r).const_mul (1 - 2 * (r : ℝ)))).add
    (integrable_const ((r : ℝ) ^ 2))

/-- Exact centered second moment $\mathbb{E}_{N \sim \mathrm{Po}(r)}[(N - r)^2] = r$ for
`poissonMeasure r`. -/
theorem integral_sq_sub_poissonMeasure (r : ℝ≥0) :
    (∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r) = (r : ℝ) := by
  have hfact : (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂poissonMeasure r) = (r : ℝ) ^ 2 := by
    rw [ProbabilityTheory.integral_poissonMeasure]
    simpa [smul_eq_mul] using (hasSum_factorial_two_poissonMeasure r).tsum_eq
  have hdecomp : (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) + (1 - 2 * (r : ℝ)) * (k : ℝ) + (r : ℝ) ^ 2 := by
    ext k; ring
  rw [hdecomp, integral_add ((integrable_factorial_two_poissonMeasure r).fun_add
    ((integrable_natCast_poissonMeasure r).const_mul _)) (integrable_const _),
    integral_add (integrable_factorial_two_poissonMeasure r)
      ((integrable_natCast_poissonMeasure r).const_mul _),
    hfact, integral_const_mul, integral_natCast_poissonMeasure, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- The `ProbabilityTheory.variance` of `k ↦ (k : ℝ)` under `poissonMeasure r` equals `r`. -/
theorem variance_natCast_poissonMeasure (r : ℝ≥0) :
    variance (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) = (r : ℝ) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_natCast_poissonMeasure, integral_sq_sub_poissonMeasure]

private theorem memLp_two_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure r) := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
  have hdecomp : (fun k : ℕ ↦ (k : ℝ) ^ 2) =
      fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2 + 2 * (r : ℝ) * (k : ℝ) - (r : ℝ) ^ 2 := by
    ext k; ring
  rw [hdecomp]
  exact ((integrable_sq_sub_poissonMeasure r).add
    ((integrable_natCast_poissonMeasure r).const_mul (2 * (r : ℝ)))).sub
    (integrable_const ((r : ℝ) ^ 2))

/-- Ensemble-averaging variance $\mathrm{Var}\bigl(\frac{1}{M}\sum_{m=1}^M X_m\bigr) = \frac{r}{M}$
for $M \neq 0$ independent `poissonMeasure r` samples on the canonical product space, establishing
the $O(M^{-1/2})$ root-mean-square decay of stochastic ensemble fluctuations. -/
theorem variance_ensembleMean_poissonMeasure_pi {M : ℕ} (hM : M ≠ 0) (r : ℝ≥0) :
    variance (fun ω : Fin M → ℕ ↦ (∑ m : Fin M, (ω m : ℝ)) / (M : ℝ))
      (Measure.pi fun _ : Fin M ↦ poissonMeasure r) = (r : ℝ) / (M : ℝ) := by
  have hM_real : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hrew : (fun ω : Fin M → ℕ ↦ (∑ m : Fin M, (ω m : ℝ)) / (M : ℝ)) =
      fun ω ↦ (M : ℝ)⁻¹ * (∑ m : Fin M, fun ω' : Fin M → ℕ ↦ (ω' m : ℝ)) ω := by
    ext ω; simp [div_eq_inv_mul]
  rw [hrew, variance_const_mul,
    variance_sum_pi (fun _ ↦ memLp_two_natCast_poissonMeasure r)]
  simp only [variance_natCast_poissonMeasure, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hM_real]

/-- State space of discrete microstate bin values $F_i^l$ (or bin densities $f_i^l$) across $n$
subsystems and $N_b$ spatial bins. -/
abbrev BinState (n Nb : ℕ) :=
  Fin n → Fin Nb → ℝ

/-- Total particle count $\sum_{i=1}^n \sum_{l=1}^{N_b} F_i^l$ across all subsystems and bins. -/
def totalBinParticles {n Nb : ℕ} (F : BinState n Nb) : ℝ :=
  ∑ i : Fin n, ∑ l : Fin Nb, F i l

/-- Unfolding equation for `totalBinParticles`. -/
theorem totalBinParticles_def {n Nb : ℕ} (F : BinState n Nb) :
    totalBinParticles F = ∑ i : Fin n, ∑ l : Fin Nb, F i l := by
  rfl

/-- Discrete reaction propensity $a_{lm}^{hk} = F_h^l f_k^m \eta_{hk}(u_l, u_m) \Delta u$ for an
interaction between subsystem $h$ in bin $l$ and subsystem $k$ in bin $m$. -/
def tauLeapPropensity {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ) (grid : Fin Nb → ℝ) (Δu : ℝ)
    (F f : BinState n Nb) (h k : Fin n) (l m : Fin Nb) : ℝ :=
  F h l * f k m * η h k (grid l) (grid m) * Δu

/-- Unfolding equation for `tauLeapPropensity`. -/
theorem tauLeapPropensity_def {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ) (grid : Fin Nb → ℝ)
    (Δu : ℝ) (F f : BinState n Nb) (h k : Fin n) (l m : Fin Nb) :
    tauLeapPropensity η grid Δu F f h k l m =
      F h l * f k m * η h k (grid l) (grid m) * Δu := by
  rfl

/-- Net particle-count increment from `Nreact` reactions in channel $(h, k, l, m)$, removing
`Nreact` particles from $(h, l)$ and adding `Nreact` particles to
$(\mathrm{target}(h, k), \phi_{hk}(l, m))$. -/
def tauLeapChannelDelta {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb)
    (h k : Fin n) (l m : Fin Nb) (Nreact : ℝ) : BinState n Nb :=
  fun i b ↦
    (if i = target h k ∧ b = binMap h k l m then Nreact else 0) -
      (if i = h ∧ b = l then Nreact else 0)

/-- Unfolding equation for `tauLeapChannelDelta`. -/
theorem tauLeapChannelDelta_def {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb)
    (h k : Fin n) (l m : Fin Nb) (Nreact : ℝ) (i : Fin n) (b : Fin Nb) :
    tauLeapChannelDelta target binMap h k l m Nreact i b =
      (if i = target h k ∧ b = binMap h k l m then Nreact else 0) -
        (if i = h ∧ b = l then Nreact else 0) := by
  rfl

/-- Full single-step Tau-leaping update summing `tauLeapChannelDelta` over all interaction channels
$(h, k, l, m)$. -/
def tauLeapStep {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb) (F : BinState n Nb)
    (NreactTensor : Fin n → Fin n → Fin Nb → Fin Nb → ℝ) : BinState n Nb :=
  fun i b ↦
    F i b +
      ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
        tauLeapChannelDelta target binMap h k l m (NreactTensor h k l m) i b

/-- Unfolding equation for `tauLeapStep`. -/
theorem tauLeapStep_def {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb) (F : BinState n Nb)
    (NreactTensor : Fin n → Fin n → Fin Nb → Fin Nb → ℝ) (i : Fin n) (b : Fin Nb) :
    tauLeapStep target binMap F NreactTensor i b =
      F i b +
        ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
          tauLeapChannelDelta target binMap h k l m (NreactTensor h k l m) i b := by
  rfl

private theorem sum_ite_pair_eq {n Nb : ℕ} (i₀ : Fin n) (b₀ : Fin Nb) (val : ℝ) :
    (∑ i : Fin n, ∑ b : Fin Nb, if i = i₀ ∧ b = b₀ then val else 0) = val := by
  have hinner : ∀ i : Fin n,
      (∑ b : Fin Nb, if i = i₀ ∧ b = b₀ then val else 0) = if i = i₀ then val else 0 := fun i ↦ by
    by_cases hi : i = i₀
    · simp [hi]
    · simp [hi]
  simp_rw [hinner]
  simp

/-- Each discrete reaction channel has zero net particle change across all subsystems and bins,
including self-transitions $(\mathrm{target}(h, k), \phi_{hk}(l, m)) = (h, l)$. -/
theorem totalBinParticles_tauLeapChannelDelta {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb)
    (h k : Fin n) (l m : Fin Nb) (Nreact : ℝ) :
    totalBinParticles (tauLeapChannelDelta target binMap h k l m Nreact) = 0 := by
  unfold totalBinParticles tauLeapChannelDelta
  simp_rw [Finset.sum_sub_distrib, sum_ite_pair_eq]
  exact sub_self Nreact

private theorem sum_sum4_comm {α : Type*} [Fintype α] {n Nb : ℕ}
    (g : α → Fin n → Fin n → Fin Nb → Fin Nb → ℝ) :
    (∑ a : α, ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb, g a h k l m) =
      ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb, ∑ a : α, g a h k l m := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact Finset.sum_comm

/-- Pathwise exact particle conservation for `tauLeapStep`: every realization of the channel
reaction counts `NreactTensor` preserves `totalBinParticles` identically. -/
theorem totalBinParticles_tauLeapStep {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb) (F : BinState n Nb)
    (NreactTensor : Fin n → Fin n → Fin Nb → Fin Nb → ℝ) :
    totalBinParticles (tauLeapStep target binMap F NreactTensor) = totalBinParticles F := by
  unfold totalBinParticles tauLeapStep
  simp_rw [Finset.sum_add_distrib]
  have hzero :
      (∑ i : Fin n, ∑ b : Fin Nb, ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
        tauLeapChannelDelta target binMap h k l m (NreactTensor h k l m) i b) = 0 := by
    simp_rw [sum_sum4_comm]
    have hchan : ∀ h k l m,
        (∑ i : Fin n, ∑ b : Fin Nb,
          tauLeapChannelDelta target binMap h k l m (NreactTensor h k l m) i b) = 0 :=
      fun h k l m ↦ totalBinParticles_tauLeapChannelDelta target binMap h k l m _
    simp [hchan]
  rw [hzero, add_zero]

/-- Multi-step pathwise particle conservation along any Tau-leaping sample trajectory. -/
theorem totalBinParticles_tauLeapTrajectory {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb) {F : ℕ → BinState n Nb}
    {NreactSeq : ℕ → Fin n → Fin n → Fin Nb → Fin Nb → ℝ}
    (hstep : ∀ s, F (s + 1) = tauLeapStep target binMap (F s) (NreactSeq s)) (steps : ℕ) :
    totalBinParticles (F steps) = totalBinParticles (F 0) := by
  induction steps with
  | zero => rfl
  | succ s ih => rw [hstep s, totalBinParticles_tauLeapStep, ih]

/-- Bochner integrability of the Poisson-sampled single-channel Tau-leaping update. -/
theorem integrable_tauLeapChannelDelta_poissonMeasure {n Nb : ℕ}
    (target : Fin n → Fin n → Fin n) (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb)
    (h k : Fin n) (l m : Fin Nb) (r : ℝ≥0) (i : Fin n) (b : Fin Nb) :
    Integrable (fun count : ℕ ↦ tauLeapChannelDelta target binMap h k l m (count : ℝ) i b)
      (poissonMeasure r) := by
  have hlin : (fun count : ℕ ↦ tauLeapChannelDelta target binMap h k l m (count : ℝ) i b) =
      fun count : ℕ ↦ tauLeapChannelDelta target binMap h k l m 1 i b * (count : ℝ) := by
    ext count; unfold tauLeapChannelDelta; split_ifs <;> ring
  rw [hlin]
  exact (integrable_natCast_poissonMeasure r).const_mul _

/-- Expected-drift consistency for Tau-leaping: for propensity $a_{\mathrm{chan}} \ge 0$ and time
step $\tau > 0$, dividing the expected channel increment under
$N_{lm}^{hk} \sim \mathrm{Po}(a_{\mathrm{chan}} \tau)$ by $\tau$ recovers the exact discrete kinetic
drift $(1_{(i, b) = (\mathrm{target}(h, k), \phi_{hk}(l, m))} - 1_{(i, b) = (h, l)})
a_{\mathrm{chan}}$. -/
theorem integral_tauLeapChannelDelta_div_tau {n Nb : ℕ} (target : Fin n → Fin n → Fin n)
    (binMap : Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb)
    (h k : Fin n) (l m : Fin Nb) {a_chan τ : ℝ} (ha : 0 ≤ a_chan) (hτ : 0 < τ)
    (i : Fin n) (b : Fin Nb) :
    (∫ count : ℕ, tauLeapChannelDelta target binMap h k l m (count : ℝ) i b
        ∂poissonMeasure ⟨a_chan * τ, mul_nonneg ha hτ.le⟩) / τ =
      tauLeapChannelDelta target binMap h k l m a_chan i b := by
  set r : ℝ≥0 := ⟨a_chan * τ, mul_nonneg ha hτ.le⟩
  have hr : (r : ℝ) = a_chan * τ := rfl
  have hlin : (fun count : ℕ ↦ tauLeapChannelDelta target binMap h k l m (count : ℝ) i b) =
      fun count : ℕ ↦ tauLeapChannelDelta target binMap h k l m 1 i b * (count : ℝ) := by
    ext count; unfold tauLeapChannelDelta; split_ifs <;> ring
  rw [hlin, integral_const_mul, integral_natCast_poissonMeasure r, hr,
    ← mul_assoc, mul_div_cancel_right₀ _ hτ.ne']
  unfold tauLeapChannelDelta
  split_ifs <;> ring

/-! ### Section 5.2 & Appendix F: Hybrid stochastic–deterministic algorithm (Algorithm 3) -/

/-- High-density regime predicate $f_h(x) / \Delta u > \theta \wedge f_k(y) / \Delta u > \theta$
selecting the deterministic interaction update in the hybrid simulation scheme. -/
def isDeterministicRegime (Δu θ fh fk : ℝ) : Prop :=
  θ < fh / Δu ∧ θ < fk / Δu

/-- Unfolding equivalence for `isDeterministicRegime`. -/
theorem isDeterministicRegime_def (Δu θ fh fk : ℝ) :
    isDeterministicRegime Δu θ fh fk ↔ θ < fh / Δu ∧ θ < fk / Δu := by
  rfl

/-- Classical decidability of `isDeterministicRegime` inherited from the linear order on `ℝ`. -/
noncomputable instance instDecidableIsDeterministicRegime (Δu θ fh fk : ℝ) :
    Decidable (isDeterministicRegime Δu θ fh fk) :=
  inferInstanceAs (Decidable (θ < fh / Δu ∧ θ < fk / Δu))

/-- Pairwise interaction rate $\lambda_{hk, lm} = \eta_{hk}(u_l, u_m) f_h(u_l) f_k(u_m) \Delta u^2$
in the hybrid stochastic–deterministic scheme. -/
def hybridPairLambda {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ) (grid : Fin Nb → ℝ) (Δu : ℝ)
    (f : BinState n Nb) (h k : Fin n) (l m : Fin Nb) : ℝ :=
  η h k (grid l) (grid m) * f h l * f k m * Δu ^ 2

/-- Unfolding equation for `hybridPairLambda`. -/
theorem hybridPairLambda_def {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ) (grid : Fin Nb → ℝ)
    (Δu : ℝ) (f : BinState n Nb) (h k : Fin n) (l m : Fin Nb) :
    hybridPairLambda η grid Δu f h k l m =
      η h k (grid l) (grid m) * f h l * f k m * Δu ^ 2 := by
  rfl

/-- Discrete loss rate $L_i(u) = f_i(u) \sum_k \sum_{x \in D_k} \eta_{ik}(u, x) f_k(x) \Delta u$ in
the hybrid stochastic–deterministic scheme. -/
def hybridLoss {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ) (grid : Fin Nb → ℝ) (Δu : ℝ)
    (f : BinState n Nb) (i : Fin n) (u_idx : Fin Nb) : ℝ :=
  f i u_idx * ∑ k : Fin n, ∑ m : Fin Nb, η i k (grid u_idx) (grid m) * f k m * Δu

/-- Unfolding equation for `hybridLoss`. -/
theorem hybridLoss_def {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ) (grid : Fin Nb → ℝ)
    (Δu : ℝ) (f : BinState n Nb) (i : Fin n) (u_idx : Fin Nb) :
    hybridLoss η grid Δu f i u_idx =
      f i u_idx * ∑ k : Fin n, ∑ m : Fin Nb, η i k (grid u_idx) (grid m) * f k m * Δu := by
  rfl

/-- Hybrid gain accumulator $\Delta f_i(u)$ blending deterministic high-density increments
$\lambda_{hk, lm} T_{hk}^i \tau$ with Poisson-sampled low-density increments
$\Delta N_{hk, lm} T_{hk}^i$. -/
noncomputable def hybridGain {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ) (grid : Fin Nb → ℝ)
    (Δu θ τ : ℝ) (f : BinState n Nb) (ΔN : Fin n → Fin n → Fin Nb → Fin Nb → ℝ)
    (i : Fin n) (u_idx : Fin Nb) : ℝ :=
  ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
    if isDeterministicRegime Δu θ (f h l) (f k m) then
      hybridPairLambda η grid Δu f h k l m * Kdisc h k i l m u_idx * τ
    else
      ΔN h k l m * Kdisc h k i l m u_idx

/-- Unfolding equation for `hybridGain`. -/
theorem hybridGain_def {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ) (grid : Fin Nb → ℝ)
    (Δu θ τ : ℝ) (f : BinState n Nb) (ΔN : Fin n → Fin n → Fin Nb → Fin Nb → ℝ)
    (i : Fin n) (u_idx : Fin Nb) :
    hybridGain η Kdisc grid Δu θ τ f ΔN i u_idx =
      ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
        if isDeterministicRegime Δu θ (f h l) (f k m) then
          hybridPairLambda η grid Δu f h k l m * Kdisc h k i l m u_idx * τ
        else
          ΔN h k l m * Kdisc h k i l m u_idx := by
  rfl

/-- Full single-step update $f_i(u) + \Delta f_i(u) - L_i(u)\tau$ of the hybrid
stochastic–deterministic simulation scheme. -/
noncomputable def hybridStep {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ) (grid : Fin Nb → ℝ)
    (Δu θ τ : ℝ) (f : BinState n Nb) (ΔN : Fin n → Fin n → Fin Nb → Fin Nb → ℝ) :
    BinState n Nb :=
  fun i u_idx ↦ f i u_idx + hybridGain η Kdisc grid Δu θ τ f ΔN i u_idx -
    hybridLoss η grid Δu f i u_idx * τ

/-- Unfolding equation for `hybridStep`. -/
theorem hybridStep_def {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ) (grid : Fin Nb → ℝ)
    (Δu θ τ : ℝ) (f : BinState n Nb) (ΔN : Fin n → Fin n → Fin Nb → Fin Nb → ℝ)
    (i : Fin n) (u_idx : Fin Nb) :
    hybridStep η Kdisc grid Δu θ τ f ΔN i u_idx =
      f i u_idx + hybridGain η Kdisc grid Δu θ τ f ΔN i u_idx -
        hybridLoss η grid Δu f i u_idx * τ := by
  rfl

/-- Exact discrete outflow identity: the grid-weighted sum of `hybridLoss * τ` equals the sum of
`hybridPairLambda * τ` across all pairs $(h, k, l, m)$. -/
theorem sum_hybridLoss_mul_tau_mul_du {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (grid : Fin Nb → ℝ) (Δu τ : ℝ) (f : BinState n Nb) :
    (∑ i : Fin n, ∑ u_idx : Fin Nb, hybridLoss η grid Δu f i u_idx * τ * Δu) =
      ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
        hybridPairLambda η grid Δu f h k l m * τ := by
  unfold hybridLoss hybridPairLambda
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hinner : ∀ l : Fin Nb,
      f h l * (∑ k : Fin n, ∑ m : Fin Nb, η h k (grid l) (grid m) * f k m * Δu) * τ * Δu =
        ∑ k : Fin n, ∑ m : Fin Nb, η h k (grid l) (grid m) * f h l * f k m * Δu ^ 2 * τ :=
      fun l ↦ by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Exact single-step discrete mass change of `hybridStep` under discrete transition kernel
normalization $\sum_i \sum_u K_{hk}^i(u_l, u_m, u) \Delta u = 1$: deterministic channels cancel
their outflow identically, leaving only low-density stochastic fluctuations
$\Delta N_{hk, lm} - \lambda_{hk, lm} \tau$. -/
theorem sum_hybridStep_mul_du_sub {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    {Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ} (grid : Fin Nb → ℝ)
    {Δu : ℝ} (θ τ : ℝ) (f : BinState n Nb) (ΔN : Fin n → Fin n → Fin Nb → Fin Nb → ℝ)
    (hK : ∀ h k l m, ∑ i : Fin n, ∑ u_idx : Fin Nb, Kdisc h k i l m u_idx * Δu = 1) :
    (∑ i : Fin n, ∑ u_idx : Fin Nb, hybridStep η Kdisc grid Δu θ τ f ΔN i u_idx * Δu) -
        (∑ i : Fin n, ∑ u_idx : Fin Nb, f i u_idx * Δu) =
      ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
        if isDeterministicRegime Δu θ (f h l) (f k m) then 0
        else ΔN h k l m - hybridPairLambda η grid Δu f h k l m * τ := by
  have hgain_sum :
      (∑ i : Fin n, ∑ u_idx : Fin Nb, hybridGain η Kdisc grid Δu θ τ f ΔN i u_idx * Δu) =
        ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
          if isDeterministicRegime Δu θ (f h l) (f k m) then
            hybridPairLambda η grid Δu f h k l m * τ
          else
            ΔN h k l m := by
    unfold hybridGain
    simp_rw [Finset.sum_mul, sum_sum4_comm]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · have hrw : ∀ i u_idx,
          hybridPairLambda η grid Δu f h k l m * Kdisc h k i l m u_idx * τ * Δu =
            (hybridPairLambda η grid Δu f h k l m * τ) * (Kdisc h k i l m u_idx * Δu) :=
        fun _ _ ↦ by ring
      simp_rw [hrw, ← Finset.mul_sum, hK h k l m, mul_one]
    · simp_rw [mul_assoc, ← Finset.mul_sum, hK h k l m, mul_one]
  unfold hybridStep
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hgain_sum, sum_hybridLoss_mul_tau_mul_du]
  have hcancel : ∀ A G L : ℝ, A + G - L - A = G - L := fun _ _ _ ↦ by ring
  rw [hcancel]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

/-- High-density deterministic regime mass conservation for `hybridStep`: when every pair satisfies
`isDeterministicRegime` or matches its Poisson mean $\lambda_{hk, lm} \tau$, total discrete grid
mass $\sum_{i, u} f_i(u) \Delta u$ is conserved identically for every time step $\tau$. -/
theorem sum_hybridStep_mul_du_eq_of_all_deterministic {n Nb : ℕ}
    (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    {Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ} (grid : Fin Nb → ℝ)
    {Δu θ : ℝ} (τ : ℝ) {f : BinState n Nb} (ΔN : Fin n → Fin n → Fin Nb → Fin Nb → ℝ)
    (hK : ∀ h k l m, ∑ i : Fin n, ∑ u_idx : Fin Nb, Kdisc h k i l m u_idx * Δu = 1)
    (hdet : ∀ h k l m,
      isDeterministicRegime Δu θ (f h l) (f k m) ∨
        ΔN h k l m = hybridPairLambda η grid Δu f h k l m * τ) :
    (∑ i : Fin n, ∑ u_idx : Fin Nb, hybridStep η Kdisc grid Δu θ τ f ΔN i u_idx * Δu) =
      ∑ i : Fin n, ∑ u_idx : Fin Nb, f i u_idx * Δu := by
  refine sub_eq_zero.mp ?_
  rw [sum_hybridStep_mul_du_sub η grid θ τ f ΔN hK]
  refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rcases hdet h k l m with hreg | hmean
  · simp [hreg]
  · simp [hmean]

/-- Evaluating `hybridGain` at the Poisson mean $\Delta N_{hk, lm} = \lambda_{hk, lm} \tau$
collapses both regime branches to the exact deterministic gain, eliminating $\theta$. -/
theorem hybridGain_at_poissonMean_eq {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ) (grid : Fin Nb → ℝ)
    (Δu θ τ : ℝ) (f : BinState n Nb) (i : Fin n) (u_idx : Fin Nb) :
    hybridGain η Kdisc grid Δu θ τ f (fun h k l m ↦ hybridPairLambda η grid Δu f h k l m * τ)
        i u_idx =
      ∑ h : Fin n, ∑ k : Fin n, ∑ l : Fin Nb, ∑ m : Fin Nb,
        hybridPairLambda η grid Δu f h k l m * Kdisc h k i l m u_idx * τ := by
  unfold hybridGain
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · rfl
  · ring

/-- Threshold invariance of `hybridStep` in expectation: when $\Delta N = \lambda \tau$,
`hybridStep` is completely independent of the deterministic–stochastic cutoff parameter
$\theta \in \mathbb{R}$. -/
theorem hybridStep_at_poissonMean_indep_theta {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ) (grid : Fin Nb → ℝ)
    (Δu θ₁ θ₂ τ : ℝ) (f : BinState n Nb) :
    hybridStep η Kdisc grid Δu θ₁ τ f
        (fun h k l m ↦ hybridPairLambda η grid Δu f h k l m * τ) =
      hybridStep η Kdisc grid Δu θ₂ τ f
        (fun h k l m ↦ hybridPairLambda η grid Δu f h k l m * τ) := by
  ext i u_idx
  unfold hybridStep
  rw [hybridGain_at_poissonMean_eq, hybridGain_at_poissonMean_eq]

/-- Threshold-invariant mean mass conservation for `hybridStep`: under discrete transition kernel
normalization, replacing $\Delta N$ by its Poisson mean $\lambda_{hk, lm} \tau$ conserves total
discrete grid mass $\sum_{i, u} f_i(u) \Delta u$ identically for every threshold
$\theta \in \mathbb{R}$. -/
theorem sum_hybridStep_at_poissonMean_mul_du {n Nb : ℕ} (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    {Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ} (grid : Fin Nb → ℝ)
    {Δu : ℝ} (θ τ : ℝ) (f : BinState n Nb)
    (hK : ∀ h k l m, ∑ i : Fin n, ∑ u_idx : Fin Nb, Kdisc h k i l m u_idx * Δu = 1) :
    (∑ i : Fin n, ∑ u_idx : Fin Nb,
        hybridStep η Kdisc grid Δu θ τ f
          (fun h k l m ↦ hybridPairLambda η grid Δu f h k l m * τ) i u_idx * Δu) =
      ∑ i : Fin n, ∑ u_idx : Fin Nb, f i u_idx * Δu :=
  sum_hybridStep_mul_du_eq_of_all_deterministic η grid τ _ hK fun _ _ _ _ ↦ Or.inr rfl

/-- Exact Poisson expectation consistency for each low-density stochastic pair in the hybrid
scheme: when $\Delta N_{hk, lm} \sim \mathrm{Po}(\lambda_{hk, lm} \tau)$
($\lambda_{hk, lm} \tau \ge 0$), the expected gain contribution
$\mathbb{E}[\Delta N_{hk, lm} T_{hk}^i]$ matches the high-density deterministic contribution
$\lambda_{hk, lm} T_{hk}^i \tau$ identically. -/
theorem integral_hybridStochasticChannel_poissonMeasure {n Nb : ℕ}
    (η : Fin n → Fin n → ℝ → ℝ → ℝ)
    (Kdisc : Fin n → Fin n → Fin n → Fin Nb → Fin Nb → Fin Nb → ℝ) (grid : Fin Nb → ℝ)
    (Δu τ : ℝ) (f : BinState n Nb) (h k i : Fin n) (l m u_idx : Fin Nb)
    (hrate : 0 ≤ hybridPairLambda η grid Δu f h k l m * τ) :
    (∫ count : ℕ, (count : ℝ) * Kdisc h k i l m u_idx
        ∂poissonMeasure ⟨hybridPairLambda η grid Δu f h k l m * τ, hrate⟩) =
      hybridPairLambda η grid Δu f h k l m * Kdisc h k i l m u_idx * τ := by
  set r : ℝ≥0 := ⟨hybridPairLambda η grid Δu f h k l m * τ, hrate⟩
  have hr : (r : ℝ) = hybridPairLambda η grid Δu f h k l m * τ := rfl
  rw [integral_mul_const, integral_natCast_poissonMeasure r, hr]
  ring

end Papers.arxiv_2512_10027

end
