module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v1), https://arxiv.org/abs/2501.16415v1, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16415.FockSpectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Free-Energy and Impurity-Entropy Definitions

Core definitions, integration-by-parts identities, temperature-derivative relations
($S_{\mathrm{imp}} = -\partial_T F_{\mathrm{imp}}$), and finite-$N$ / $N = 2M$ mode-sum free
energies for the boundary-defect quantum $XX$ chain (Eqs. (7)–(8) and `main.tex:279–290` of
Tang–Kattel–Pixley–Andrei, `arXiv:2501.16415v1`).

All definitions and theorems use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_16415

open Filter MeasureTheory Set
open scoped Topology

private lemma sq_lt_two_of_lt_sqrt {J : ℝ} (h0 : 0 ≤ J) (h2 : J < Real.sqrt 2) : J ^ 2 < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
private lemma two_lt_sq_of_sqrt_lt {J : ℝ} (h2 : Real.sqrt 2 < J) : 2 < J ^ 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
private lemma sq_ne_two_of_ne_sqrt {J : ℝ} (h0 : 0 < J) (hne : J ≠ Real.sqrt 2) : J ^ 2 ≠ 2 :=
  fun h ↦ hne <| by rw [← Real.sqrt_sq h0.le, h]
private lemma phaseShiftDeriv_denom_pos_lower {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    ∃ m : ℝ, 0 < m ∧ ∀ k : ℝ, m ≤ (2 - J ^ 2) ^ 2 * Real.cos k ^ 2 + J ^ 4 * Real.sin k ^ 2 := by
  refine ⟨min ((2 - J ^ 2) ^ 2) (J ^ 4),
    lt_min (sq_pos_of_ne_zero (sub_ne_zero.mpr h2.symm)) (by positivity), fun k ↦ ?_⟩
  nlinarith [Real.cos_sq_add_sin_sq k, min_le_left ((2 - J ^ 2) ^ 2) (J ^ 4),
    min_le_right ((2 - J ^ 2) ^ 2) (J ^ 4), sq_nonneg (Real.cos k), sq_nonneg (Real.sin k)]
private lemma abs_phaseShiftDeriv_le {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, |phaseShiftDeriv J k| ≤ C := by
  obtain ⟨m, hm, hden⟩ := phaseShiftDeriv_denom_pos_lower h0 h2
  refine ⟨(|J ^ 2 * (2 - J ^ 2)| + 1) / m, by positivity, fun k ↦ ?_⟩
  rw [phaseShiftDeriv_def, abs_div, abs_of_pos (lt_of_lt_of_le hm (hden k))]
  exact div_le_div₀ (by positivity) (by linarith) hm (hden k)
private lemma continuous_phaseShiftDeriv {J : ℝ} (h0 : 0 < J) (h2 : J ^ 2 ≠ 2) :
    Continuous (phaseShiftDeriv J) := by
  obtain ⟨_, _, hden⟩ := phaseShiftDeriv_denom_pos_lower h0 h2
  exact funext (phaseShiftDeriv_def J) ▸
    continuous_const.div (by fun_prop) fun k h ↦ by linarith [hden k]
private lemma one_add_exp_ne_zero (u : ℝ) : 1 + Real.exp u ≠ 0 := by positivity
private lemma log_one_add_exp_le_exp (u : ℝ) : Real.log (1 + Real.exp u) ≤ Real.exp u :=
  (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
private lemma log_one_add_exp_le_log_two {u : ℝ} (hu : u ≤ 0) :
    Real.log (1 + Real.exp u) ≤ Real.log 2 :=
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.mpr hu])
private lemma hasDerivAt_log_one_add_exp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp (f t))) (f' / (1 + Real.exp (-f x))) x := by
  refine ((((Real.hasDerivAt_exp _).comp x hf).const_add 1).log
    (one_add_exp_ne_zero _)).congr_deriv ?_
  rw [Function.comp_apply, div_eq_div_iff (one_add_exp_ne_zero _) (one_add_exp_ne_zero _)]
  linear_combination f' * (by simp [← Real.exp_add] : Real.exp (f x) * Real.exp (-f x) = 1)
private lemma hasDerivAt_const_div (c : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun t ↦ c / t) (-c / T ^ 2) T :=
  ((hasDerivAt_const T c).div (hasDerivAt_id T) hT).congr_deriv (by simp)
private lemma cos_nonneg_halfPi {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ 2 * Real.cos k :=
  mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hk.1], hk.2⟩)
private lemma log_sqrt_two_eq : Real.log (Real.sqrt 2) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.log_sqrt (by norm_num)]; ring
private lemma tendsto_log_one_add_exp_div_atTop (c : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (c / T))) atTop (nhds (Real.log 2)) :=
  (Real.continuousAt_log (by norm_num)).tendsto.comp <| by
    simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.tendsto 0).comp ((tendsto_const_nhds (x := c)).div_atTop tendsto_id))
private lemma tendsto_log_one_add_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (-c / T))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h : Tendsto (fun T : ℝ ↦ Real.log (1 + Real.exp (-(c * T⁻¹)))) (nhdsWithin 0 (Ioi 0))
      (nhds (Real.log 1)) := (Real.continuousAt_log one_ne_zero).tendsto.comp <| by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero)))
  simpa [Real.log_one, div_eq_mul_inv, neg_mul] using h

/-! ### 1. Single-Mode Free Energy and Fermi Entropy -/
/-- Single-mode thermal factor $f_T(k) = \ln(1 + e^{-(2/T)\cos k})$ (Eq. (7)).
Eqs. (7)–(8) use the half-normalized $H_s / 2$ excitation energy $2 \cos k$ (whereas
`spinHamiltonian` has commutator excitation gap $4 \cos k$); see `spinFreeEnergy` and
`spinFreeEnergy_physTemp` for the exact trace bridge on `QubitSpace (N + 1)`. -/
noncomputable def modeFreeEnergy (T k : ℝ) : ℝ := Real.log (1 + Real.exp (-2 * Real.cos k / T))
/-- Definitional expansion of `modeFreeEnergy`. -/
theorem modeFreeEnergy_def (T k : ℝ) : modeFreeEnergy T k =
    Real.log (1 + Real.exp (-2 * Real.cos k / T)) := by rfl
/-- Strict positivity of `modeFreeEnergy T k`. -/
theorem modeFreeEnergy_pos (T k : ℝ) : 0 < modeFreeEnergy T k :=
  (modeFreeEnergy_def T k).symm ▸ Real.log_pos (by linarith [Real.exp_pos (-2 * Real.cos k / T)])
/-- Value of `modeFreeEnergy` at the Fermi point $k = \pi / 2$. -/
@[simp] theorem modeFreeEnergy_pi_div_two (T : ℝ) :
    modeFreeEnergy T (Real.pi / 2) = Real.log 2 := by
  rw [modeFreeEnergy_def, Real.cos_pi_div_two]; norm_num
private lemma continuous_modeFreeEnergy (T : ℝ) : Continuous (modeFreeEnergy T) :=
  (funext (modeFreeEnergy_def T)) ▸ ((by fun_prop : Continuous fun k : ℝ ↦
    1 + Real.exp (-2 * Real.cos k / T)).log fun _ ↦ one_add_exp_ne_zero _)
private lemma modeFreeEnergy_le_log_two {T k : ℝ} (hT : 0 < T) (hk : k ∈ Icc 0 (Real.pi / 2)) :
    modeFreeEnergy T k ≤ Real.log 2 := (modeFreeEnergy_def T k).symm ▸ log_one_add_exp_le_log_two
  (div_nonpos_of_nonpos_of_nonneg (by linarith [cos_nonneg_halfPi hk]) hT.le)
/-- Momentum derivative $\partial_k f_T(k) = \frac{(2/T)\sin k}{1 + e^{(2/T)\cos k}}$. -/
theorem hasDerivAt_modeFreeEnergy_k (T k : ℝ) : HasDerivAt (modeFreeEnergy T)
    ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) k := by
  have hcos : HasDerivAt (fun x ↦ -2 * Real.cos x / T) ((2 / T) * Real.sin k) k := by
    convert ((Real.hasDerivAt_cos k).const_mul (-2 : ℝ)).div_const T using 1; ring
  exact ((hasDerivAt_log_one_add_exp hcos).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (modeFreeEnergy_def T x).symm)).congr_deriv
    (by rw [show -(-2 * Real.cos k / T) = 2 * Real.cos k / T by ring])
/-- High-temperature limit $\lim_{T \to \infty} f_T(k) = \ln 2$. -/
theorem tendsto_modeFreeEnergy_atTop (k : ℝ) :
    Tendsto (fun T ↦ modeFreeEnergy T k) atTop (nhds (Real.log 2)) :=
  (tendsto_log_one_add_exp_div_atTop (-2 * Real.cos k)).congr fun T ↦
    (modeFreeEnergy_def T k).symm
/-- Low-temperature limit $\lim_{T \to 0^+} f_T(k) = 0$ for $k \in [0, \pi / 2)$. -/
theorem tendsto_modeFreeEnergy_nhdsGT_zero {k : ℝ} (hk0 : 0 ≤ k) (hkpi : k < Real.pi / 2) :
    Tendsto (fun T ↦ modeFreeEnergy T k) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  (tendsto_log_one_add_exp_neg_div_nhdsGT_zero (mul_pos zero_lt_two
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hkpi⟩))).congr fun T ↦ by
    rw [modeFreeEnergy_def, show -2 * Real.cos k / T = -(2 * Real.cos k) / T by ring]
/-- Vanishing of $T f_T(k)$ as $T \to 0^+$ for $k \in [0, \pi / 2]$. -/
theorem tendsto_mul_modeFreeEnergy_nhdsGT_zero {k : ℝ} (hk0 : 0 ≤ k) (hkpi : k ≤ Real.pi / 2) :
    Tendsto (fun T ↦ T * modeFreeEnergy T k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := squeeze_zero'
  (by filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      exact mul_nonneg hT.le (modeFreeEnergy_pos T k).le)
  (by filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      exact mul_le_mul_of_nonneg_left (modeFreeEnergy_le_log_two hT ⟨hk0, hkpi⟩) hT.le)
  (by simpa using
    ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (Real.log 2))
/-- Single-mode fermionic entropy $s_{\mathrm{F}}(T, E)$ (`main.tex:279–290`). -/
noncomputable def fermiModeEntropy (T E : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-E / T)) + (E / T) / (1 + Real.exp (E / T))
/-- Definitional expansion of `fermiModeEntropy`. -/
theorem fermiModeEntropy_def (T E : ℝ) : fermiModeEntropy T E =
    Real.log (1 + Real.exp (-E / T)) + (E / T) / (1 + Real.exp (E / T)) := by rfl
private lemma continuous_fermiModeEntropy_two_cos (T : ℝ) :
    Continuous (fun k : ℝ ↦ fermiModeEntropy T (2 * Real.cos k)) :=
  (funext fun k ↦ fermiModeEntropy_def T (2 * Real.cos k)) ▸ (((by fun_prop : Continuous fun
    k : ℝ ↦ 1 + Real.exp (-(2 * Real.cos k) / T)).log fun _ ↦ one_add_exp_ne_zero _).add
      ((by fun_prop : Continuous fun k : ℝ ↦ 2 * Real.cos k / T).div (by fun_prop)
        fun _ ↦ one_add_exp_ne_zero _))
/-- Non-negativity of `fermiModeEntropy T E` for $T > 0$ and $E \ge 0$. -/
theorem fermiModeEntropy_nonneg {T E : ℝ} (hT : 0 < T) (hE : 0 ≤ E) : 0 ≤ fermiModeEntropy T E :=
  (fermiModeEntropy_def T E).symm ▸
    add_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-E / T)])) (by positivity)
private lemma abs_fermiModeEntropy_two_cos_le {T k : ℝ} (hT : 0 < T)
    (hk : k ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    |fermiModeEntropy T (2 * Real.cos k)| ≤ Real.log 2 + 1 := by
  have hc := cos_nonneg_halfPi hk
  rw [abs_of_nonneg (fermiModeEntropy_nonneg hT hc), fermiModeEntropy_def]
  exact add_le_add (log_one_add_exp_le_log_two (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc) hT.le)) ((div_le_one (by positivity)).mpr
      (by linarith [Real.add_one_le_exp (2 * Real.cos k / T)]))
/-- Zero-energy fermionic entropy $s_{\mathrm{F}}(T, 0) = \ln 2$. -/
@[simp] theorem fermiModeEntropy_zero_energy (T : ℝ) : fermiModeEntropy T 0 = Real.log 2 := by
  rw [fermiModeEntropy_def]; norm_num
private theorem hasDerivAt_neg_mul_log_one_add_exp {T : ℝ} (hT : 0 < T) (E : ℝ) :
    HasDerivAt (fun t ↦ -t * Real.log (1 + Real.exp (-E / t))) (-fermiModeEntropy T E) T := by
  refine (((hasDerivAt_id T).neg).mul (hasDerivAt_log_one_add_exp
    (by simpa [neg_neg] using hasDerivAt_const_div (-E) hT.ne'))).congr_deriv ?_
  rw [fermiModeEntropy_def, Pi.neg_apply, id_eq]; simp only [neg_div, neg_neg]
  field_simp [hT.ne', one_add_exp_ne_zero (E / T)]; ring
/-- Derivative $\partial_T [-T f_T(k)] = -s_{\mathrm{F}}(T, 2 \cos k)$ ($T > 0$). -/
theorem hasDerivAt_neg_mul_modeFreeEnergy_T {T : ℝ} (hT : 0 < T) (k : ℝ) :
    HasDerivAt (fun t ↦ -t * modeFreeEnergy t k) (-fermiModeEntropy T (2 * Real.cos k)) T :=
  (hasDerivAt_neg_mul_log_one_add_exp hT (2 * Real.cos k)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; rw [modeFreeEnergy_def]; ring_nf)
/-- High-temperature limit $\lim_{T \to \infty} s_{\mathrm{F}}(T, E) = \ln 2$. -/
theorem tendsto_fermiModeEntropy_atTop (E : ℝ) :
    Tendsto (fun T ↦ fermiModeEntropy T E) atTop (nhds (Real.log 2)) := by
  have h0 : Tendsto (fun T : ℝ ↦ E / T) atTop (nhds 0) :=
    (tendsto_const_nhds (x := E)).div_atTop tendsto_id
  have h2 : Tendsto (fun T : ℝ ↦ (E / T) / (1 + Real.exp (E / T))) atTop (nhds 0) := by
    simpa [Pi.div_def] using h0.div ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.tendsto 0).comp h0)) (by norm_num)
  simpa [fermiModeEntropy_def] using (tendsto_log_one_add_exp_div_atTop (-E)).add h2
/-- Low-temperature limit $\lim_{T \to 0^+} s_{\mathrm{F}}(T, E) = 0$ for $E > 0$. -/
theorem tendsto_fermiModeEntropy_nhdsGT_zero {E : ℝ} (hE : 0 < E) :
    Tendsto (fun T ↦ fermiModeEntropy T E) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h2 : Tendsto (fun T : ℝ ↦ (E / T) / (1 + Real.exp (E / T)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero' ?_ ?_ ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
        Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (nhds 0)).comp
        (Tendsto.const_mul_atTop hE tendsto_inv_nhdsGT_zero)) <;>
      filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    · positivity
    · rw [Function.comp_apply, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv E T]
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (by linarith)
  simpa [fermiModeEntropy_def] using (tendsto_log_one_add_exp_neg_div_nhdsGT_zero hE).add h2
/-- Temperature derivative
$\partial_T s_{\mathrm{F}}(T, E) = \frac{E^2 e^{E/T}}{T^3 (1 + e^{E/T})^2}$ for $T > 0$. -/
theorem hasDerivAt_fermiModeEntropy_T {T : ℝ} (hT : 0 < T) (E : ℝ) :
    HasDerivAt (fun t ↦ fermiModeEntropy t E)
      (E ^ 2 * Real.exp (E / T) / (T ^ 3 * (1 + Real.exp (E / T)) ^ 2)) T := by
  have hqp := hasDerivAt_const_div E hT.ne'
  refine (((hasDerivAt_log_one_add_exp
      (by simpa [neg_neg] using hasDerivAt_const_div (-E) hT.ne')).add
    (hqp.div (((Real.hasDerivAt_exp _).comp T hqp).const_add 1)
      (one_add_exp_ne_zero _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (fermiModeEntropy_def t E).symm)).congr_deriv ?_
  simp only [Function.comp_apply, neg_div, neg_neg]
  field_simp [hT.ne', one_add_exp_ne_zero (E / T)]; ring
/-- For any $E > 0$, $T \mapsto s_{\mathrm{F}}(T, E)$ is strictly increasing on $(0, \infty)$. -/
theorem fermiModeEntropy_strictMonoOn_T {E : ℝ} (hE : 0 < E) :
    StrictMonoOn (fun t ↦ fermiModeEntropy t E) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t (ht : 0 < t) ↦ (hasDerivAt_fermiModeEntropy_T ht E).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      rw [interior_Ioi] at ht; change 0 < t at ht
      rw [(hasDerivAt_fermiModeEntropy_T ht E).deriv]; positivity

/-! ### 2. Thermodynamic-Limit Impurity Free Energy and Entropy -/
/-- Scattering-continuum impurity free energy (Eq. (8)), covering $J = \sqrt{2}$ via its
Dirac boundary zero-mode half-contribution. Uses the half-normalized $H_s / 2$ excitation energies
$2 \cos k$ (`spinFreeEnergy` provides the exact trace bridge to `spinHamiltonian`). -/
noncomputable def scatteringImpurityFreeEnergy (J T : ℝ) : ℝ :=
  if J = Real.sqrt 2 then -(T / 2) * Real.log 2 - (T / 2) * Real.log (1 + Real.exp (-2 / T))
  else -(T / 2) * Real.log 2 -
    (T / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k * phaseShiftDeriv J k
/-- Definitional expansion of `scatteringImpurityFreeEnergy`. -/
theorem scatteringImpurityFreeEnergy_def (J T : ℝ) : scatteringImpurityFreeEnergy J T =
    if J = Real.sqrt 2 then -(T / 2) * Real.log 2 - (T / 2) * Real.log (1 + Real.exp (-2 / T))
    else -(T / 2) * Real.log 2 - (T / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k * phaseShiftDeriv J k := by rfl
private lemma scatteringImpurityFreeEnergy_ibp_aux {J T : ℝ} (hJ0 : 0 < J) (hJsq : J ^ 2 ≠ 2) :
    ∫ k in (0 : ℝ)..(Real.pi / 2), modeFreeEnergy T k * phaseShiftDeriv J k =
      Real.log 2 * phaseShift J (Real.pi / 2) -
        ∫ k in (0 : ℝ)..(Real.pi / 2),
          phaseShift J k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b :=
    Real.pi / 2) (fun k _ ↦ (hasDerivAt_modeFreeEnergy_k T k).continuousAt.continuousWithinAt)
    (by simpa [uIcc_of_le hpi] using continuousOn_phaseShift hJsq)
    (fun k _ ↦ hasDerivAt_modeFreeEnergy_k T k)
    (fun k hk ↦ hasDerivAt_phaseShift hJ0.ne' (by rw [min_eq_left hpi] at hk; exact hk.1)
      (by rw [max_eq_right hpi] at hk; linarith [hk.2, Real.pi_pos]))
    (((by fun_prop : Continuous fun k : ℝ ↦ (2 / T) * Real.sin k).div (by fun_prop)
      fun _ ↦ one_add_exp_ne_zero _).intervalIntegrable 0 _)
    ((continuous_phaseShiftDeriv hJ0 hJsq).intervalIntegrable 0 _)
  rw [hibp, modeFreeEnergy_pi_div_two, phaseShift_zero, mul_zero, sub_zero,
    intervalIntegral.integral_congr fun k _ ↦ mul_comm _ (phaseShift J k)]
/-- Integration-by-parts equivalence with Eq. (8) for $0 < J < \sqrt{2}$. -/
theorem scatteringImpurityFreeEnergy_eq_ibp {J T : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    (hT : 0 < T) : scatteringImpurityFreeEnergy J T = -T * Real.log 2 + (T / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2),
        phaseShift J k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) := by
  have hJsq := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  rw [scatteringImpurityFreeEnergy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne),
    scatteringImpurityFreeEnergy_ibp_aux hJ0 hJsq.ne, phaseShift_pi_div_two hJ0.ne',
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hJsq.le))]
  field_simp [Real.pi_ne_zero]; ring
/-- Integration-by-parts equivalence with Eq. (8) for $J > \sqrt{2}$, where
$\delta_J(\pi/2) = -\pi/2$ cancels the $-\frac{T}{2} \ln 2$ constant term. -/
theorem scatteringImpurityFreeEnergy_eq_ibp_gt_sqrt_two {J T : ℝ} (hJ2 : Real.sqrt 2 < J)
    (hT : 0 < T) : scatteringImpurityFreeEnergy J T = (T / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2),
        phaseShift J k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hJ2
  have hJsq := two_lt_sq_of_sqrt_lt hJ2
  rw [scatteringImpurityFreeEnergy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne'),
    scatteringImpurityFreeEnergy_ibp_aux hJ0 hJsq.ne', phaseShift_pi_div_two hJ0.ne',
    ite_eq_left_iff.mpr (fun h ↦ absurd hJsq h)]
  field_simp [Real.pi_ne_zero]; ring
/-- Eq. (8) limit representation at $J = \sqrt{2}$, where $\delta_{\sqrt{2}}(k) = \pi/2$ on
$(0, \pi/2]$ gives a Dirac boundary zero-mode half-contribution. -/
theorem scatteringImpurityFreeEnergy_eq_ibp_at_sqrt_two (T : ℝ) :
    scatteringImpurityFreeEnergy (Real.sqrt 2) T = -T * Real.log 2 + (T / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2),
        (Real.pi / 2) * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun k _ ↦ hasDerivAt_modeFreeEnergy_k T k)
    (((by fun_prop : Continuous fun k : ℝ ↦ (2 / T) * Real.sin k).div (by fun_prop)
      fun _ ↦ one_add_exp_ne_zero _).intervalIntegrable 0 (Real.pi / 2))
  rw [intervalIntegral.integral_const_mul, hftc, modeFreeEnergy_pi_div_two, modeFreeEnergy_def,
    Real.cos_zero, scatteringImpurityFreeEnergy_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  field_simp [Real.pi_ne_zero]; ring
/-- Bound-mode excitation energy $E_B(J) = J^2 / \sqrt{J^2 - 1} = 2 \cosh t_\infty$ for
$J > \sqrt{2}$, where $t_\infty = \frac{1}{2} \ln(J^2 - 1)$. Uses the half-normalized $H_s / 2$
energy scale (`spinHamiltonian` has commutator gap $2 J^2 / \sqrt{J^2 - 1}$). -/
noncomputable def boundModeEnergy (J : ℝ) : ℝ := J ^ 2 / Real.sqrt (J ^ 2 - 1)
/-- Definitional expansion of `boundModeEnergy`. -/
theorem boundModeEnergy_def (J : ℝ) : boundModeEnergy J = J ^ 2 / Real.sqrt (J ^ 2 - 1) := by rfl
/-- Identification $E_B(J) = 2 \cosh t_\infty$ with $t_\infty = \frac{1}{2} \ln(J^2 - 1)$
for $J > \sqrt{2}$. -/
theorem boundModeEnergy_eq_two_mul_cosh {J : ℝ} (hJ2 : Real.sqrt 2 < J) :
    boundModeEnergy J = 2 * Real.cosh ((1 / 2) * Real.log (J ^ 2 - 1)) := by
  have hJsq : 1 < J ^ 2 - 1 := by linarith [two_lt_sq_of_sqrt_lt hJ2]
  have hs : 0 < Real.sqrt (J ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  rw [boundModeEnergy_def, Real.cosh_eq, Real.exp_neg,
    show Real.exp ((1 / 2) * Real.log (J ^ 2 - 1)) = Real.sqrt (J ^ 2 - 1) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; congr 1; ring]
  field_simp [hs.ne']; rw [Real.sq_sqrt (by linarith)]; ring
/-- Positivity of `boundModeEnergy J` for $J > \sqrt{2}$. -/
theorem boundModeEnergy_pos {J : ℝ} (h2 : Real.sqrt 2 < J) : 0 < boundModeEnergy J :=
  (boundModeEnergy_def J).symm ▸ div_pos (by linarith [two_lt_sq_of_sqrt_lt h2])
    (Real.sqrt_pos.mpr (by linarith [two_lt_sq_of_sqrt_lt h2]))
/-- Bound-mode impurity free energy $-T \ln(1 + e^{-E_B(J)/T})$ for $J > \sqrt{2}$. -/
noncomputable def boundModeFreeEnergy (J T : ℝ) : ℝ :=
  -T * Real.log (1 + Real.exp (-boundModeEnergy J / T))
/-- Definitional expansion of `boundModeFreeEnergy`. -/
theorem boundModeFreeEnergy_def (J T : ℝ) : boundModeFreeEnergy J T =
    -T * Real.log (1 + Real.exp (-boundModeEnergy J / T)) := by rfl
/-- Full impurity free energy $F_{\mathrm{imp}}(J, T)$ with the bound mode for $J > \sqrt{2}$
(Eq. (8)). -/
noncomputable def impurityFreeEnergy (J T : ℝ) : ℝ :=
  scatteringImpurityFreeEnergy J T + if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0
/-- Definitional expansion of `impurityFreeEnergy`. -/
theorem impurityFreeEnergy_def (J T : ℝ) : impurityFreeEnergy J T =
    scatteringImpurityFreeEnergy J T +
      if Real.sqrt 2 < J then boundModeFreeEnergy J T else 0 := by rfl
/-- Exact thermodynamic impurity entropy $S_{\mathrm{imp}}(J, T)$ (`main.tex:279–290`). -/
noncomputable def impurityEntropy (J T : ℝ) : ℝ :=
  if J = Real.sqrt 2 then (1 / 2) * Real.log 2 + (1 / 2) * fermiModeEntropy T 2
  else (1 / 2) * Real.log 2 + (1 / Real.pi) *
    (∫ k in (0 : ℝ)..(Real.pi / 2), fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) +
    if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0
/-- Definitional expansion of `impurityEntropy`. -/
theorem impurityEntropy_def (J T : ℝ) : impurityEntropy J T =
    if J = Real.sqrt 2 then (1 / 2) * Real.log 2 + (1 / 2) * fermiModeEntropy T 2
    else (1 / 2) * Real.log 2 + (1 / Real.pi) * (∫ k in (0 : ℝ)..(Real.pi / 2),
        fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) +
      if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0 := by rfl
private theorem hasDerivAt_scatteringImpurityFreeEnergy_T {J T : ℝ} (hJ0 : 0 < J)
    (hJne : J ≠ Real.sqrt 2) (hT : 0 < T) :
    HasDerivAt (scatteringImpurityFreeEnergy J) (-(1 / 2) * Real.log 2 - (1 / Real.pi) *
      ∫ k in (0 : ℝ)..(Real.pi / 2),
        fermiModeEntropy T (2 * Real.cos k) * phaseShiftDeriv J k) T := by
  have hJsq := sq_ne_two_of_ne_sqrt hJ0 hJne; have hvc := continuous_phaseShiftDeriv hJ0 hJsq
  obtain ⟨C, _, hC_bound⟩ := abs_phaseShiftDeriv_le hJ0 hJsq
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := Real.pi / 2) (F := fun t k ↦ (-t * modeFreeEnergy t k) * phaseShiftDeriv J k)
    (F' := fun t k ↦ (-fermiModeEntropy t (2 * Real.cos k)) * phaseShiftDeriv J k)
    (bound := fun _ ↦ (Real.log 2 + 1) * C) (Ioi_mem_nhds hT)
    ((eventually_gt_nhds hT).mono fun t _ ↦
      ((continuous_const.mul (continuous_modeFreeEnergy t)).mul hvc).aestronglyMeasurable)
    (((continuous_const.mul (continuous_modeFreeEnergy T)).mul hvc).intervalIntegrable 0 _)
    ((continuous_fermiModeEntropy_two_cos T).neg.mul hvc).aestronglyMeasurable
    (Eventually.of_forall fun k hk t (ht : 0 < t) ↦ by
      rw [uIoc_of_le (by positivity)] at hk; rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_mul (abs_fermiModeEntropy_two_cos_le ht ⟨hk.1.le, hk.2⟩) (hC_bound k)
        (abs_nonneg _) (by positivity [Real.log_pos one_lt_two]))
    (intervalIntegrable_const (μ := volume)) (Eventually.of_forall fun k _ t (ht : 0 < t) ↦
      (hasDerivAt_neg_mul_modeFreeEnergy_T ht k).mul_const (phaseShiftDeriv J k))).2
  refine (((hasDerivAt_id T).const_mul (-(1 / 2) * Real.log 2)).add
    (hint.const_mul (1 / Real.pi))).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      rw [scatteringImpurityFreeEnergy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hJne]
      dsimp only [Pi.add_apply, id_eq]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring) |>.congr_deriv
    (by simp_rw [neg_mul, intervalIntegral.integral_neg]; ring)
/-- First thermodynamic relation $S_{\mathrm{imp}}(J, T) = -\partial_T F_{\mathrm{imp}}(J, T)$
for all $J > 0$, $J \ne \sqrt{2}$, and $T > 0$ (`main.tex:279`). -/
theorem hasDerivAt_impurityFreeEnergy_T {J T : ℝ} (hJ0 : 0 < J) (hJne : J ≠ Real.sqrt 2)
    (hT : 0 < T) : HasDerivAt (impurityFreeEnergy J) (-impurityEntropy J T) T := by
  have hbnd : HasDerivAt (fun t ↦ if Real.sqrt 2 < J then boundModeFreeEnergy J t else 0)
      (-(if Real.sqrt 2 < J then fermiModeEntropy T (boundModeEnergy J) else 0)) T := by
    split_ifs with hgt
    · exact (hasDerivAt_neg_mul_log_one_add_exp hT (boundModeEnergy J)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (boundModeFreeEnergy_def J t).symm)
    · simpa using hasDerivAt_const T (0 : ℝ)
  refine ((hasDerivAt_scatteringImpurityFreeEnergy_T hJ0 hJne hT).add hbnd).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (impurityFreeEnergy_def J t).symm) |>.congr_deriv ?_
  rw [impurityEntropy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hJne]; ring
/-- First thermodynamic relation $S_{\mathrm{imp}}(J, T) = -\partial_T F_{\mathrm{imp}}(J, T)$
for every $J > 0$ (including $J = \sqrt{2}$) and $T > 0$ (`main.tex:279`). -/
theorem hasDerivAt_impurityFreeEnergy_T_all {J T : ℝ} (hJ0 : 0 < J) (hT : 0 < T) :
    HasDerivAt (impurityFreeEnergy J) (-impurityEntropy J T) T := by
  rcases eq_or_ne J (Real.sqrt 2) with rfl | hne
  · refine (((((hasDerivAt_id T).const_mul (-(1 / 2) * Real.log 2)).add
      ((hasDerivAt_neg_mul_log_one_add_exp hT 2).const_mul (1 / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        rw [impurityFreeEnergy_def, scatteringImpurityFreeEnergy_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero]
        dsimp only [Pi.add_apply, id_eq]; ring)).congr_deriv ?_)
    rw [impurityEntropy_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  · exact hasDerivAt_impurityFreeEnergy_T hJ0 hne hT

/-! ### 3. Finite-Size Mode-Sum Free Energies -/
/-- Free energy of the uncoupled $N$-site Majorana chain (Eq. (7)). -/
noncomputable def discreteUncoupledFreeEnergyN (T : ℝ) (N : ℕ) : ℝ :=
  -T * ∑ j ∈ Finset.Icc 1 (N / 2), modeFreeEnergy T (uncoupledMomentum N j)
/-- Definitional expansion of `discreteUncoupledFreeEnergyN`. -/
theorem discreteUncoupledFreeEnergyN_def (T : ℝ) (N : ℕ) : discreteUncoupledFreeEnergyN T N =
    -T * ∑ j ∈ Finset.Icc 1 (N / 2), modeFreeEnergy T (uncoupledMomentum N j) := by rfl
/-- Free energy of the uncoupled $N = 2M$ Majorana chain (Eq. (7)). -/
noncomputable def discreteUncoupledFreeEnergy (T : ℝ) (M : ℕ) : ℝ :=
  discreteUncoupledFreeEnergyN T (2 * M)
/-- Definitional expansion of `discreteUncoupledFreeEnergy`. -/
theorem discreteUncoupledFreeEnergy_def (T : ℝ) (M : ℕ) : discreteUncoupledFreeEnergy T M =
    -T * ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j) := by
  simp only [discreteUncoupledFreeEnergy, discreteUncoupledFreeEnergyN_def,
    show (2 * M) / 2 = M by omega]
/-- Finite-chain boundary bound-mode free energy $-T \ln(1 + e^{-(2 \cosh t_N) / T})$ when
$N \ge 1$ and $2 + 2 / N < J^2$ ($0$ otherwise). -/
noncomputable def discreteBoundFreeEnergyN (J T : ℝ) (N : ℕ) : ℝ :=
  if 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
    -T * Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J N)) / T))
  else 0
/-- Definitional expansion of `discreteBoundFreeEnergyN`. -/
theorem discreteBoundFreeEnergyN_def (J T : ℝ) (N : ℕ) : discreteBoundFreeEnergyN J T N =
    if 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
      -T * Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J N)) / T))
    else 0 := by rfl
/-- Finite-chain boundary bound-mode free energy $-T \ln(1 + e^{-(2 \cosh t_{2M}) / T})$ when
$M \ge 1$ and $2 + 2 / (2M) < J^2$ ($0$ otherwise). -/
noncomputable def discreteBoundFreeEnergy (J T : ℝ) (M : ℕ) : ℝ :=
  discreteBoundFreeEnergyN J T (2 * M)
/-- Definitional expansion of `discreteBoundFreeEnergy`. -/
theorem discreteBoundFreeEnergy_def (J T : ℝ) (M : ℕ) : discreteBoundFreeEnergy J T M =
    if 1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2 then
      -T * Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J (2 * M))) / T))
    else 0 := by
  simp only [discreteBoundFreeEnergy, discreteBoundFreeEnergyN_def,
    show (1 ≤ 2 * M) ↔ (1 ≤ M) by omega, Nat.cast_mul, Nat.cast_ofNat]
/-- Free energy of the coupled $(N + 1)$-site Majorana chain (Eq. (7)) for arbitrary $N$: includes
the Majorana zero mode, the $\lfloor (N+1)/2 \rfloor - 1$ supercritical scattering modes plus the
boundary bound mode when $N \ge 1$ and $2 + 2 / N < J^2$, the exact critical modes
`criticalMomentum` at $J = \sqrt{2}$, and the $\lfloor (N+1)/2 \rfloor$ subcritical modes
otherwise. -/
noncomputable def discreteCoupledFreeEnergyN (J T : ℝ) (N : ℕ) : ℝ :=
  if 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
    -T * (Real.log 2 +
      Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J N)) / T)) +
      ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
        modeFreeEnergy T (quantizedMomentumSupercritical J N j))
  else if J = Real.sqrt 2 then
    -T * (Real.log 2 +
      ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (criticalMomentum N j))
  else
    -T * (Real.log 2 +
      ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (quantizedMomentum J N j))
/-- Definitional expansion of `discreteCoupledFreeEnergyN`. -/
theorem discreteCoupledFreeEnergyN_def (J T : ℝ) (N : ℕ) : discreteCoupledFreeEnergyN J T N =
    if 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 then
      -T * (Real.log 2 +
        Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J N)) / T)) +
        ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1),
          modeFreeEnergy T (quantizedMomentumSupercritical J N j))
    else if J = Real.sqrt 2 then
      -T * (Real.log 2 +
        ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (criticalMomentum N j))
    else
      -T * (Real.log 2 +
        ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (quantizedMomentum J N j)) := by rfl
/-- Free energy of the coupled $(2M + 1)$-site Majorana chain (Eq. (7)). -/
noncomputable def discreteCoupledFreeEnergy (J T : ℝ) (M : ℕ) : ℝ :=
  discreteCoupledFreeEnergyN J T (2 * M)
/-- Definitional expansion of `discreteCoupledFreeEnergy`. -/
theorem discreteCoupledFreeEnergy_def (J T : ℝ) (M : ℕ) : discreteCoupledFreeEnergy J T M =
    if 1 ≤ M ∧ 2 + 2 / (2 * (M : ℝ)) < J ^ 2 then
      -T * (Real.log 2 +
        Real.log (1 + Real.exp (-(2 * Real.cosh (boundModeDecay J (2 * M))) / T)) +
        ∑ j ∈ Finset.Icc 1 (M - 1),
          modeFreeEnergy T (quantizedMomentumSupercritical J (2 * M) j))
    else if J = Real.sqrt 2 then
      -T * (Real.log 2 + ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (criticalMomentum (2 * M) j))
    else
      -T * (Real.log 2 +
        ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (quantizedMomentum J (2 * M) j)) := by
  simp only [discreteCoupledFreeEnergy, discreteCoupledFreeEnergyN_def,
    show (2 * M + 1) / 2 = M by omega, show (1 ≤ 2 * M) ↔ (1 ≤ M) by omega,
    Nat.cast_mul, Nat.cast_ofNat]
/-- Free energy of the $N$-site bulk spin chain without impurity ($2 \lfloor N/2 \rfloor$ bulk
Dirac modes plus one zero-energy Dirac mode when $N$ is odd). -/
noncomputable def discreteBulkFreeEnergyN (T : ℝ) (N : ℕ) : ℝ :=
  -T * ((if Even N then 0 else Real.log 2) +
    2 * ∑ j ∈ Finset.Icc 1 (N / 2), modeFreeEnergy T (uncoupledMomentum N j))
/-- Definitional expansion of `discreteBulkFreeEnergyN`. -/
theorem discreteBulkFreeEnergyN_def (T : ℝ) (N : ℕ) : discreteBulkFreeEnergyN T N =
    -T * ((if Even N then 0 else Real.log 2) +
      2 * ∑ j ∈ Finset.Icc 1 (N / 2), modeFreeEnergy T (uncoupledMomentum N j)) := by rfl
/-- Free energy of the $N = 2M$ bulk spin chain without impurity ($2M$ bulk Dirac modes). -/
noncomputable def discreteBulkFreeEnergy (T : ℝ) (M : ℕ) : ℝ :=
  discreteBulkFreeEnergyN T (2 * M)
/-- Definitional expansion of `discreteBulkFreeEnergy`. -/
theorem discreteBulkFreeEnergy_def (T : ℝ) (M : ℕ) : discreteBulkFreeEnergy T M =
    -T * (2 * ∑ j ∈ Finset.Icc 1 M, modeFreeEnergy T (uncoupledMomentum (2 * M) j)) := by
  simp only [discreteBulkFreeEnergy, discreteBulkFreeEnergyN_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul M) h),
    zero_add, show (2 * M) / 2 = M by omega]
/-- Finite-size impurity free energy $F_{\mathrm{imp}}(J, T, N)$ for arbitrary $N$
(Eqs. (7)–(8)). -/
noncomputable def discreteImpurityFreeEnergyN (J T : ℝ) (N : ℕ) : ℝ :=
  discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N -
    discreteBulkFreeEnergyN T N
/-- Definitional expansion of `discreteImpurityFreeEnergyN`. -/
theorem discreteImpurityFreeEnergyN_def (J T : ℝ) (N : ℕ) : discreteImpurityFreeEnergyN J T N =
    discreteUncoupledFreeEnergyN T N + discreteCoupledFreeEnergyN J T N -
      discreteBulkFreeEnergyN T N := by rfl
/-- Finite-size impurity free energy $F_{\mathrm{imp}}(J, T, 2M)$ (Eqs. (7)–(8)). -/
noncomputable def discreteImpurityFreeEnergy (J T : ℝ) (M : ℕ) : ℝ :=
  discreteImpurityFreeEnergyN J T (2 * M)
/-- Definitional expansion of `discreteImpurityFreeEnergy`. -/
theorem discreteImpurityFreeEnergy_def (J T : ℝ) (M : ℕ) :
    discreteImpurityFreeEnergy J T M = discreteUncoupledFreeEnergy T M +
      discreteCoupledFreeEnergy J T M - discreteBulkFreeEnergy T M := by rfl

/-! ### 4. Thermodynamic-Limit Convergence from Finite Chains -/
private lemma compact_Icc_uc_bound {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 (Real.pi / 2))) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ Icc 0 (Real.pi / 2), |φ x| ≤ C) ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Icc 0 (Real.pi / 2), ∀ y ∈ Icc 0 (Real.pi / 2), |x - y| < δ → |φ x - φ y| < ε := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine ⟨max C₀ 1, by positivity, fun x hx ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC₀ x hx) (le_max_left _ _), fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ by
    simpa [Real.dist_eq] using h x hx y hy (by rwa [Real.dist_eq])⟩
private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ C ε : ℝ} (hC : 0 < C)
    (ha : |a₂ - a₁| ≤ ε / (2 * C)) (hb : |b₂ - b₁| ≤ ε / (2 * C))
    (hb₂ : |b₂| ≤ C) (ha₁ : |a₁| ≤ C) : |a₂ * b₂ - a₁ * b₁| ≤ ε := by
  rw [show a₂ * b₂ - a₁ * b₁ = (a₂ - a₁) * b₂ + a₁ * (b₂ - b₁) by ring]
  have hε : ε / (2 * C) * C + C * (ε / (2 * C)) = ε := by field_simp [hC.ne']; ring
  linarith [abs_add_le ((a₂ - a₁) * b₂) (a₁ * (b₂ - b₁)), abs_mul (a₂ - a₁) b₂,
    abs_mul a₁ (b₂ - b₁), mul_le_mul ha hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha),
    mul_le_mul ha₁ hb (abs_nonneg _) hC.le]
private lemma tendsto_riemannSum_phaseShift_nat {T : ℝ} (hT : 0 < T)
    (φ : ℝ → ℝ) (hφ_on : ContinuousOn φ (Icc 0 (Real.pi / 2)))
    (m : ℕ → ℕ) (hm_tail : ∀ᶠ N in atTop, N / 2 - 1 ≤ m N ∧ m N ≤ N / 2)
    (k₂ : ℕ → ℕ → ℝ)
    (hk₂_spec : ∀ᶠ N in atTop, ∀ j ∈ Finset.Icc 1 (m N),
      k₂ N j ∈ Ioo 0 (Real.pi / 2) ∧ ((N : ℝ) + 1) * k₂ N j + φ (k₂ N j) = Real.pi * (j : ℝ))
    (hk₂_diff : ∀ᶠ N in atTop, ∀ j ∈ Finset.Icc 1 (m N),
      |k₂ N j - uncoupledMomentum N j| ≤ (Real.pi / 2) / ((N : ℝ) + 1)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m N),
        -(modeFreeEnergy T (k₂ N j) - modeFreeEnergy T (uncoupledMomentum N j)))
      atTop (nhds ((1 / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2),
        φ k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))))) := by
  let f := modeFreeEnergy T
  let f' (k : ℝ) : ℝ := (2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))
  let g (k : ℝ) : ℝ := φ k * f' k
  have hf'_on : ContinuousOn f' (Icc 0 (Real.pi / 2)) := ((by fun_prop : Continuous fun k : ℝ ↦
    (2 / T) * Real.sin k).div (by fun_prop) fun _ ↦ one_add_exp_ne_zero _).continuousOn
  have hg_on := hφ_on.mul hf'_on
  obtain ⟨C₁, _, hC₁, hps_uc⟩ := compact_Icc_uc_bound hφ_on
  obtain ⟨C₂, _, hC₂, hf'_uc⟩ := compact_Icc_uc_bound hf'_on
  let C : ℝ := max C₁ C₂; have hC_pos : 0 < C := lt_max_of_lt_left (by positivity)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hps_uc ((ε / 2) / (2 * C)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hf'_uc ((ε / 2) / (2 * C)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ((3 * Real.pi / 2) / min δ₁ δ₂) (4 * C ^ 2 / ε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm_tail.and (hk₂_spec.and hk₂_diff))
  refine ⟨max (max N₀ N₁) 2, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN_gt := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left _ _).trans
    ((le_max_left _ _).trans hN)))
  obtain ⟨⟨hm_lo, hm_hi⟩, hspecN, hdiffN⟩ := hN₁ N ((le_max_right _ _).trans
    ((le_max_left _ _).trans hN))
  let d : ℝ := (N : ℝ) + 1; have hd_pos : 0 < d := by positivity
  have hstep : (3 * Real.pi / 2) / d < min δ₁ δ₂ := (div_lt_iff₀ hd_pos).mpr (by
    dsimp only [d]
    nlinarith [(div_lt_iff₀ (lt_min hδ₁_pos hδ₂_pos)).mp (lt_of_le_of_lt (le_max_left _ _)
      hN_gt), Real.pi_pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  let x (j : ℕ) : ℝ := Real.pi * (j : ℝ) / d
  have hx_mem {j : ℕ} (hj : j ≤ N / 2) : x j ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity,
    (div_le_div_iff₀ hd_pos (by norm_num)).mpr <| by
      have hjN : ((2 * j : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hjN; dsimp only [d]
      calc Real.pi * (j : ℝ) * 2 = Real.pi * (2 * (j : ℝ)) := by ring
        _ ≤ Real.pi * ((N : ℝ) + 1) := by gcongr⟩
  have hx_le (j : ℕ) : x j ≤ x (j + 1) := by dsimp only [x]; gcongr; exact Nat.le_succ j
  have hsub (j : ℕ) : x (j + 1) - x j = Real.pi / d := by dsimp only [x]; push_cast; ring
  have hint {a b : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2)) :
      IntervalIntegrable g volume a b := (hg_on.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := m N)
    fun j hj ↦ hint (hx_mem (hj.le.trans hm_hi)) (hx_mem (hj.trans_le hm_hi))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hint (hx_mem (Nat.zero_le _)) (hx_mem hm_hi)) (hint (hx_mem hm_hi) ⟨by positivity, le_rfl⟩)
  rw [show x 0 = 0 by simp [x]] at h1 h2
  rw [dist_eq_norm, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Order.succ_eq_add_one, Nat.add_sub_cancel]; simp_rw [add_comm 1]
  rw [← h2, ← h1, mul_add, Finset.mul_sum, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sub_le _ _)
    ((add_lt_add_of_le_of_lt (b := ε / 2) (d := ε / 2) ?_ ?_).trans_eq (add_halves ε))
  · refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ (ε / 2) / d)
        fun k hk ↦ ?_).trans (by
      have hmR : 2 * (m N : ℝ) ≤ d := by
        have hcast : ((2 * m N : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hcast; exact hcast
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc',
        div_le_div_iff₀ hd_pos (by norm_num)]
      nlinarith [hε])
    have hkN := Finset.mem_range.mp hk
    have hk_mem : k + 1 ∈ Finset.Icc 1 (m N) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let k₁ := uncoupledMomentum N (k + 1); let k₂' := k₂ N (k + 1)
    have hk₁_eq : k₁ = x (k + 1) := by
      dsimp only [k₁, x]; rw [uncoupledMomentum_def]
    obtain ⟨hk₂_ioo, hk₂_eq⟩ := hspecN (k + 1) hk_mem
    have hk_diff : k₂' - k₁ = -φ k₂' / d := by
      rw [hk₁_eq, eq_div_iff hd_pos.ne', sub_mul]; dsimp only [x]
      rw [div_mul_cancel₀ _ hd_pos.ne']; dsimp only [d, k₂'] at hk₂_eq ⊢; linarith
    have hk_abs : |k₂' - k₁| ≤ (Real.pi / 2) / d := hdiffN (k + 1) hk_mem
    have hmvt {a b : ℝ} (hab : a < b) := exists_hasDerivAt_eq_slope f f' hab
      (fun t _ ↦ (hasDerivAt_modeFreeEnergy_k T t).continuousAt.continuousWithinAt)
      fun t _ ↦ hasDerivAt_modeFreeEnergy_k T t
    have hξ_ex : ∃ ξ ∈ Icc (0 : ℝ) (Real.pi / 2), |ξ - k₁| ≤ |k₂' - k₁| ∧
        f k₂' - f k₁ = f' ξ * (k₂' - k₁) := by
      have hk₁_mem : k₁ ∈ Icc (0 : ℝ) (Real.pi / 2) := hk₁_eq ▸ hx_mem (by omega)
      rcases lt_trichotomy k₂' k₁ with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hs⟩ := hmvt hlt
        refine ⟨ξ, ⟨hk₂_ioo.1.le.trans hξ.1.le, hξ.2.le.trans hk₁_mem.2⟩,
          by rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hξ.1],
          by have := ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs).symm; linarith⟩
      · exact ⟨k₁, hk₁_mem, by simp [heq], by simp [heq]⟩
      · obtain ⟨ξ, hξ, hs⟩ := hmvt hgt
        refine ⟨ξ, ⟨hk₁_mem.1.trans hξ.1.le, hξ.2.le.trans hk₂_ioo.2.le⟩,
          by rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le),
              abs_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hξ.2],
          ((eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hs).symm⟩
    obtain ⟨ξ, hξ_mem, hξ_dist, hξ_eq⟩ := hξ_ex
    have hterm : -(f k₂' - f k₁) - (1 / Real.pi) * ∫ y in x k..x (k + 1), g y =
        (1 / Real.pi) * ∫ y in x k..x (k + 1), (φ k₂' * f' ξ - g y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint (hx_mem (by omega))
        (hx_mem (by omega))), mul_sub, intervalIntegral.integral_const, smul_eq_mul, hsub k,
        hξ_eq, hk_diff]; dsimp only [f']; field_simp [Real.pi_ne_zero]
    rw [hterm, norm_mul, Real.norm_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / 2) fun y hy ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (hx_le k)),
        hsub k])) (one_div_nonneg.mpr Real.pi_pos.le)).trans_eq
      (by field_simp [Real.pi_ne_zero, hd_pos.ne'])
    rw [uIoc_of_le (hx_le k)] at hy
    have hy_mem := Icc_subset_Icc (hx_mem (by omega)).1 (hx_mem (by omega)).2 ⟨hy.1.le, hy.2⟩
    have hy_dist : |k₁ - y| ≤ Real.pi / d := by
      rw [hk₁_eq, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hsub k, hy.1]
    have hrad : (Real.pi / 2) / d + Real.pi / d = (3 * Real.pi / 2) / d := by ring
    exact Real.norm_eq_abs _ ▸ abs_mul_sub_mul_le hC_pos (hδ₁ k₂' ⟨hk₂_ioo.1.le, hk₂_ioo.2.le⟩ y
      hy_mem (lt_of_le_of_lt ((abs_sub_le k₂' k₁ y).trans (by linarith))
        (lt_of_lt_of_le hstep (min_le_left _ _)))).le (hδ₂ ξ hξ_mem y hy_mem
      (lt_of_le_of_lt ((abs_sub_le ξ k₁ y).trans (by linarith [hξ_dist]))
        (lt_of_lt_of_le hstep (min_le_right _ _)))).le
      ((hC₂ ξ hξ_mem).trans (le_max_right _ _)) ((hC₁ y hy_mem).trans (le_max_left _ _))
  · rw [norm_mul, Real.norm_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le)]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C ^ 2) fun y hy ↦ ?_) (one_div_nonneg.mpr Real.pi_pos.le)).trans_lt ?_
    · rw [uIoc_of_le (hx_mem hm_hi).2] at hy
      have hy_mem : y ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨(hx_mem hm_hi).1.trans hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs]; dsimp only [g]; rw [abs_mul, sq]
      exact mul_le_mul ((hC₁ y hy_mem).trans (le_max_left _ _))
        ((hC₂ y hy_mem).trans (le_max_right _ _)) (abs_nonneg _) hC_pos.le
    · have hgap : N + 1 ≤ 2 * m N + 4 := by omega
      have hgapR : (N : ℝ) + 1 - 2 * (m N : ℝ) ≤ 4 := by
        have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((2 * m N + 4 : ℕ) : ℝ) := Nat.cast_le.mpr hgap
        push_cast at hcast; linarith
      have htail : Real.pi / 2 - x (m N) ≤ 2 * Real.pi / d := by
        dsimp only [x, d]
        rw [show Real.pi / 2 - Real.pi * (m N : ℝ) / ((N : ℝ) + 1) =
            Real.pi * ((N : ℝ) + 1 - 2 * (m N : ℝ)) / (2 * ((N : ℝ) + 1)) by
          field_simp [hd_pos.ne']]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgapR Real.pi_pos.le)
          (by positivity)).trans_eq (by field_simp [hd_pos.ne']; ring)
      have h1 : (1 / Real.pi) * (C ^ 2 * |Real.pi / 2 - x (m N)|) ≤ 2 * C ^ 2 / d := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hx_mem hm_hi).2)]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (sq_nonneg C))
          (one_div_nonneg.mpr Real.pi_pos.le)).trans_eq ?_
        field_simp [Real.pi_ne_zero, hd_pos.ne']
      refine h1.trans_lt ?_; rw [div_lt_div_iff₀ hd_pos (by norm_num)]
      have hN_lt := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hN_gt)
      dsimp only [d]; nlinarith [show (N : ℝ) < (N : ℝ) + 1 by linarith]
private lemma tendsto_discreteImpurityFreeEnergy_nonbound_aux {J T : ℝ} (hT : 0 < T)
    (φ : ℝ → ℝ) (hφ_on : ContinuousOn φ (Icc 0 (Real.pi / 2))) (k₂ : ℕ → ℕ → ℝ)
    (hcoup : ∀ N : ℕ, discreteCoupledFreeEnergyN J T N =
      -T * (Real.log 2 + ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (k₂ N j)))
    (hk₂_spec : ∀ N j, j ∈ Finset.Icc 1 (N / 2) →
      k₂ N j ∈ Ioo 0 (Real.pi / 2) ∧ ((N : ℝ) + 1) * k₂ N j + φ (k₂ N j) = Real.pi * (j : ℝ))
    (hk₂_diff : ∀ N j, j ∈ Finset.Icc 1 (N / 2) →
      |k₂ N j - uncoupledMomentum N j| ≤ (Real.pi / 2) / ((N : ℝ) + 1))
    (hk₂_odd : ∀ N, 1 ≤ N → ¬ Even N →
      |k₂ N ((N + 1) / 2) - Real.pi / 2| ≤ (Real.pi / 2) / ((N : ℝ) + 1)) :
    Tendsto (discreteImpurityFreeEnergyN J T) atTop
      (nhds (-T * Real.log 2 + (T / Real.pi) * ∫ k in (0 : ℝ)..(Real.pi / 2),
        φ k * ((2 / T) * Real.sin k / (1 + Real.exp (2 * Real.cos k / T))))) := by
  have hzero_lim : Tendsto (fun N : ℕ ↦
      -T * (if Even N then Real.log 2 else modeFreeEnergy T (k₂ N ((N + 1) / 2))))
      atTop (nhds (-T * Real.log 2)) := by
    have hinv : Tendsto (fun N : ℕ ↦ (Real.pi / 2) / ((N : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : Tendsto (modeFreeEnergy T) (nhds (Real.pi / 2)) (nhds (Real.log 2)) := by
      simpa [modeFreeEnergy_pi_div_two] using (continuous_modeFreeEnergy T).tendsto (Real.pi / 2)
    have hmod : Tendsto (fun N : ℕ ↦
        if Even N then Real.log 2 else modeFreeEnergy T (k₂ N ((N + 1) / 2)))
        atTop (nhds (Real.log 2)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhds_nhds.mp hcont ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hinv) δ hδ
      refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
      split_ifs with hEv
      · simpa [dist_self] using hε
      · have hpos : 0 < (Real.pi / 2) / ((N : ℝ) + 1) := by positivity [Real.pi_pos]
        have hN_lt := hN₁ N ((le_max_left _ _).trans hN)
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hN_lt
        exact hBall ((Real.dist_eq _ _ ▸ hk₂_odd N
          ((le_max_right _ _).trans hN) hEv).trans_lt hN_lt)
    exact hmod.const_mul (-T)
  have hsum_lim := tendsto_riemannSum_phaseShift_nat hT φ hφ_on (fun N ↦ N / 2)
    (Eventually.of_forall fun N ↦ ⟨Nat.sub_le _ 1, le_rfl⟩) k₂
    (Eventually.of_forall fun N j hj ↦ hk₂_spec N j hj)
    (Eventually.of_forall fun N j hj ↦ hk₂_diff N j hj)
  have hmul := hsum_lim.const_mul T; rw [← mul_assoc, mul_one_div] at hmul
  refine (hzero_lim.add hmul).congr' (eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩)
  rw [discreteImpurityFreeEnergyN_def, discreteUncoupledFreeEnergyN_def, hcoup N,
    discreteBulkFreeEnergyN_def]
  by_cases hEv : Even N
  · have hdiv : (N + 1) / 2 = N / 2 := by rcases hEv with ⟨k, rfl⟩; omega
    simp only [hEv, ↓reduceIte, zero_add, hdiv, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  · have hdiv : (N + 1) / 2 = N / 2 + 1 := by
      rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
      · exact absurd ⟨k, two_mul k⟩ hEv
      · omega
    have hsplit : ∑ j ∈ Finset.Icc 1 ((N + 1) / 2), modeFreeEnergy T (k₂ N j) =
        (∑ j ∈ Finset.Icc 1 (N / 2), modeFreeEnergy T (k₂ N j)) +
          modeFreeEnergy T (k₂ N ((N + 1) / 2)) := by
      rw [hdiv, Finset.sum_Icc_succ_top (Nat.succ_pos _)]
    simp only [hEv, ↓reduceIte, hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
/-- Thermodynamic limit $\lim_{N \to \infty} F_{\mathrm{imp}}(J, T, N) = F_{\mathrm{imp}}(J, T)$
for arbitrary bulk chain length $N$, $0 < J < \sqrt{2}$, and $T > 0$ (Eqs. (7)–(8)). -/
theorem tendsto_discreteImpurityFreeEnergy_subcritical_nat {J T : ℝ} (hJ0 : 0 < J)
    (hJ2 : J < Real.sqrt 2) (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergyN J T) atTop (nhds (impurityFreeEnergy J T)) := by
  have hJsq := sq_lt_two_of_lt_sqrt hJ0.le hJ2
  have hnot_sup : ∀ N : ℕ, ¬(1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2) := fun N ⟨_, h⟩ ↦
    by linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
  rw [impurityFreeEnergy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hJ2.le)),
    add_zero, scatteringImpurityFreeEnergy_eq_ibp hJ0 hJ2 hT]
  refine tendsto_discreteImpurityFreeEnergy_nonbound_aux hT (phaseShift J)
    (continuousOn_phaseShift hJsq.ne) (fun N j ↦ quantizedMomentum J N j) (fun N ↦ by
      rw [discreteCoupledFreeEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_sup N)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hJ2.ne)])
    (fun N j hj ↦ by
      have ⟨_, h2⟩ := Finset.mem_Icc.mp hj
      exact quantizedMomentum_spec hJ0 hJ2 (Finset.mem_Icc.mp hj).1 (by omega))
    (fun N j hj ↦ by
      have ⟨_, h2⟩ := Finset.mem_Icc.mp hj
      exact abs_quantizedMomentum_sub_uncoupledMomentum_le hJ0 hJ2 (Finset.mem_Icc.mp hj).1
        (by omega))
    fun N hN1 hOdd ↦ by
      have hmid : uncoupledMomentum N ((N + 1) / 2) = Real.pi / 2 := by
        rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
        · exact absurd ⟨k, two_mul k⟩ hOdd
        · rw [uncoupledMomentum_def, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
          push_cast; field_simp [(by positivity : 2 * (k : ℝ) + 2 ≠ 0)]; ring
      exact hmid ▸ abs_quantizedMomentum_sub_uncoupledMomentum_le hJ0 hJ2
        (N := N) (j := (N + 1) / 2) (by omega) (by omega)
/-- Thermodynamic limit $\lim_{N \to \infty} F_{\mathrm{imp}}(\sqrt{2}, T, N) =
F_{\mathrm{imp}}(\sqrt{2}, T)$ at the critical point $J = \sqrt{2}$ for arbitrary $N$,
$T > 0$. -/
theorem tendsto_discreteImpurityFreeEnergy_critical_nat {T : ℝ} (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergyN (Real.sqrt 2) T) atTop
      (nhds (impurityFreeEnergy (Real.sqrt 2) T)) := by
  have hnot_sup : ∀ N : ℕ, ¬(1 ≤ N ∧ 2 + 2 / (N : ℝ) < (Real.sqrt 2) ^ 2) := fun N ⟨_, h⟩ ↦ by
    rw [Real.sq_sqrt (by norm_num)] at h; linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
  rw [impurityFreeEnergy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero,
    scatteringImpurityFreeEnergy_eq_ibp_at_sqrt_two T]
  refine tendsto_discreteImpurityFreeEnergy_nonbound_aux hT (fun _ ↦ Real.pi / 2)
    continuousOn_const criticalMomentum (fun N ↦ by
      rw [discreteCoupledFreeEnergyN_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_sup N)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)])
    (fun N j hj ↦ ⟨criticalMomentum_mem_Ioo (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega), by
      rw [criticalMomentum_def]; field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]; ring⟩)
    (fun N j _ ↦ by
      rw [criticalMomentum_def, uncoupledMomentum_def,
        show Real.pi * ((j : ℝ) - 1 / 2) / ((N : ℝ) + 1) - Real.pi * (j : ℝ) / ((N : ℝ) + 1) =
          -((Real.pi / 2) / ((N : ℝ) + 1)) by ring,
        abs_neg, abs_of_nonneg (by positivity [Real.pi_pos])])
    fun N _ hOdd ↦ by
      rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
      · exact absurd ⟨k, two_mul k⟩ hOdd
      · rw [criticalMomentum_def, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
        rw [show Real.pi * (((k + 1 : ℕ) : ℝ) - 1 / 2) / (((2 * k + 1 : ℕ) : ℝ) + 1) -
            Real.pi / 2 = -((Real.pi / 2) / (((2 * k + 1 : ℕ) : ℝ) + 1)) by
          push_cast; field_simp [(by positivity : 2 * (k : ℝ) + 2 ≠ 0)]; ring,
          abs_neg, abs_of_nonneg (by positivity [Real.pi_pos])]
/-- Thermodynamic limit $\lim_{N \to \infty} F_{\mathrm{imp}}(J, T, N) = F_{\mathrm{imp}}(J, T)$
for arbitrary bulk chain length $N$, $J > \sqrt{2}$, and $T > 0$ (Eqs. (7)–(8)). -/
theorem tendsto_discreteImpurityFreeEnergy_supercritical_nat {J T : ℝ} (hJ2 : Real.sqrt 2 < J)
    (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergyN J T) atTop (nhds (impurityFreeEnergy J T)) := by
  have hJ0 : 0 < J := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hJ2
  have hJsq := two_lt_sq_of_sqrt_lt hJ2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (J ^ 2 - 2))
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 := by
    refine eventually_atTop.mpr ⟨max N₀ 1, fun (N : ℕ) hN ↦ ⟨(le_max_right _ _).trans hN, ?_⟩⟩
    have hlt := (div_lt_iff₀ (sub_pos.mpr hJsq)).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left _ _).trans hN)))
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hN))]
    linarith
  have hzero_lim : Tendsto (fun N : ℕ ↦
      if Even N then -T * (Real.log 2 - modeFreeEnergy T (uncoupledMomentum N (N / 2))) else 0)
      atTop (nhds 0) := by
    have hstep : Tendsto (fun N : ℕ ↦ Real.pi / (2 * ((N : ℝ) + 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos)
    have hcont : Tendsto (fun k : ℝ ↦ -T * (Real.log 2 - modeFreeEnergy T k))
        (nhds (Real.pi / 2)) (nhds 0) := by
      have hc : Continuous fun k : ℝ ↦ -T * (Real.log 2 - modeFreeEnergy T k) :=
        continuous_const.mul (continuous_const.sub (continuous_modeFreeEnergy T))
      simpa [modeFreeEnergy_pi_div_two] using hc.tendsto (Real.pi / 2)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhds_nhds.mp hcont ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hstep) δ hδ
    refine ⟨N₁, fun N hN ↦ ?_⟩
    split_ifs with hEv
    · have hdist : dist (uncoupledMomentum N (N / 2)) (Real.pi / 2) =
          Real.pi / (2 * ((N : ℝ) + 1)) := by
        rcases hEv with ⟨M, rfl⟩
        rw [Real.dist_eq, uncoupledMomentum_def, show (M + M) / 2 = M by omega,
          show Real.pi * (M : ℝ) / ((M + M : ℕ) + 1 : ℝ) - Real.pi / 2 =
            -(Real.pi / (2 * ((M + M : ℕ) + 1 : ℝ))) by
            push_cast; field_simp [(by positivity : 2 * (M : ℝ) + 1 ≠ 0)]; ring,
          abs_neg, abs_of_nonneg (by positivity [Real.pi_pos])]
      have hpos : 0 < Real.pi / (2 * ((N : ℝ) + 1)) := by positivity [Real.pi_pos]
      have hN_lt := hN₁ N hN
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hN_lt
      exact hBall (hdist.trans_lt hN_lt)
    · simpa [dist_self] using hε
  have hsum_lim := tendsto_riemannSum_phaseShift_nat hT (phaseShift J)
    (continuousOn_phaseShift hJsq.ne') (fun N ↦ (N + 1) / 2 - 1)
    (Eventually.of_forall fun N ↦ ⟨by omega, by omega⟩)
    (fun N j ↦ quantizedMomentumSupercritical J N j)
    (hev.mono fun N ⟨hN1, hJN⟩ j hj ↦ quantizedMomentumSupercritical_spec hN1 hJN
      (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega))
    (hev.mono fun N ⟨hN1, hJN⟩ j hj ↦
      abs_quantizedMomentumSupercritical_sub_uncoupledMomentum_le hN1 hJN
        (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega))
  have hscatt_lim := hsum_lim.const_mul T; rw [← mul_assoc, mul_one_div] at hscatt_lim
  rw [← scatteringImpurityFreeEnergy_eq_ibp_gt_sqrt_two hJ2 hT] at hscatt_lim
  have hbnd_lim : Tendsto (discreteBoundFreeEnergyN J T) atTop
      (nhds (boundModeFreeEnergy J T)) := by
    have hcont : Continuous fun x : ℝ ↦ -T * Real.log (1 + Real.exp (-x / T)) :=
      continuous_const.mul ((by fun_prop : Continuous fun x : ℝ ↦
        1 + Real.exp (-x / T)).log fun _ ↦ one_add_exp_ne_zero _)
    rw [boundModeFreeEnergy_def, boundModeEnergy_def]
    exact ((hcont.tendsto _).comp (tendsto_two_mul_cosh_boundModeDecay hJ2)).congr'
      (hev.mono fun N hN ↦ by
        dsimp only [Function.comp_apply]
        rw [discreteBoundFreeEnergyN_def, ite_eq_left_iff.mpr (fun h ↦ absurd hN h)])
  rw [impurityFreeEnergy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hJ2 h)]
  have htot := (hzero_lim.add hscatt_lim).add hbnd_lim; rw [zero_add] at htot
  refine htot.congr' (hev.mono fun N ⟨hN1, hJN⟩ ↦ ?_)
  have hsup : 1 ≤ N ∧ 2 + 2 / (N : ℝ) < J ^ 2 := ⟨hN1, hJN⟩
  rw [discreteImpurityFreeEnergyN_def, discreteUncoupledFreeEnergyN_def,
    discreteCoupledFreeEnergyN_def, discreteBulkFreeEnergyN_def, discreteBoundFreeEnergyN_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hsup h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hsup h)]
  by_cases hEv : Even N
  · obtain ⟨M, hMN⟩ := hEv
    have hM : N = 2 * M := by omega
    subst hM
    have hM1 : 1 ≤ M := by omega
    have hsplit : ∑ j ∈ Finset.Icc 1 ((2 * M) / 2), modeFreeEnergy T (uncoupledMomentum (2 * M) j) =
        (∑ j ∈ Finset.Icc 1 ((2 * M + 1) / 2 - 1),
          modeFreeEnergy T (uncoupledMomentum (2 * M) j)) +
          modeFreeEnergy T (uncoupledMomentum (2 * M) ((2 * M) / 2)) := by
      rw [show (2 * M) / 2 = M by omega, show (2 * M + 1) / 2 - 1 = M - 1 by omega]
      conv_lhs => rw [← Nat.sub_add_cancel hM1]
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos _), Nat.sub_add_cancel hM1]
    simp only [even_two_mul M, ↓reduceIte, zero_add, hsplit, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    ring
  · have hdiv : (N + 1) / 2 - 1 = N / 2 := by
      rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
      · exact absurd ⟨k, two_mul k⟩ hEv
      · omega
    simp only [hEv, ↓reduceIte, hdiv, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
/-- All-regime, arbitrary-$N$ thermodynamic limit
$\lim_{N \to \infty} F_{\mathrm{imp}}(J, T, N) = F_{\mathrm{imp}}(J, T)$ for every $J > 0$ and
$T > 0$ (Eqs. (7)–(8)). -/
theorem tendsto_discreteImpurityFreeEnergyN {J T : ℝ} (hJ0 : 0 < J) (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergyN J T) atTop (nhds (impurityFreeEnergy J T)) := by
  rcases lt_trichotomy J (Real.sqrt 2) with hlt | rfl | hgt
  · exact tendsto_discreteImpurityFreeEnergy_subcritical_nat hJ0 hlt hT
  · exact tendsto_discreteImpurityFreeEnergy_critical_nat hT
  · exact tendsto_discreteImpurityFreeEnergy_supercritical_nat hgt hT
/-- Thermodynamic limit $\lim_{M \to \infty} F_{\mathrm{imp}}(J, T, 2M) = F_{\mathrm{imp}}(J, T)$
for $0 < J < \sqrt{2}$ and $T > 0$ (Eqs. (7)–(8)). -/
theorem tendsto_discreteImpurityFreeEnergy {J T : ℝ} (hJ0 : 0 < J) (hJ2 : J < Real.sqrt 2)
    (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergy J T) atTop (nhds (impurityFreeEnergy J T)) :=
  (tendsto_discreteImpurityFreeEnergy_subcritical_nat hJ0 hJ2 hT).comp
    (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ 2 * M by omega) tendsto_id)
/-- Thermodynamic limit $\lim_{M \to \infty} F_{\mathrm{imp}}(J, T, 2M) = F_{\mathrm{imp}}(J, T)$
for $J > \sqrt{2}$ and $T > 0$ (Eqs. (7)–(8), including the boundary bound mode). -/
theorem tendsto_discreteImpurityFreeEnergy_gt_sqrt_two {J T : ℝ} (hJ2 : Real.sqrt 2 < J)
    (hT : 0 < T) :
    Tendsto (discreteImpurityFreeEnergy J T) atTop (nhds (impurityFreeEnergy J T)) :=
  (tendsto_discreteImpurityFreeEnergy_supercritical_nat hJ2 hT).comp
    (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ 2 * M by omega) tendsto_id)

end Papers.arxiv_2501_16415

end
