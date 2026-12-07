module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.MolchanovStep

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Continuous-Time Molchanov Formula and Discrete-Space Schrödinger Equation

This file proves the `ℓ²(ℤ, ℂ)` membership of `molchanovSol`, establishes the continuous-time
Molchanov probabilistic representation `molchanov_eq_exp` via Banach-space Grönwall uniqueness in
`ℤ →ᵇ ℂ` from the quantitative `O(h²)` step expansion in `MolchanovStep`, deduces time
differentiability and the discrete-space Schrödinger equation `i ∂_t ψ = -(λ M + V) ψ`, and
constructs a canonical probability-space realization of `(N, ξ)`.

## Main declarations

* `Papers.«arxiv-2510.12038».molchanov_memℓp`: `ℓ²(ℤ, ℂ)` membership of `molchanovSol` at every
  time `t : ℝ≥0`.
* `Papers.«arxiv-2510.12038».molchanov_eq_exp`: exact identity
  `molchanovSol P N ξ V lam ψ₀ t x = schrodingerPropagator V hV lam t ψ₀ x` for all `t : ℝ≥0`
  and `x : ℤ`.
* `Papers.«arxiv-2510.12038».molchanov_hasDerivAt_schrodinger`,
  `Papers.«arxiv-2510.12038».molchanov_schrodinger_pde`: differentiability and the discrete-space
  Schrödinger equation `i ∂_t ψ(t, x) = -(λ (M ψ(t)) x + V(x) ψ(t, x))` for `t > 0`.
* `Papers.«arxiv-2510.12038».exists_continuous_molchanov_process`: canonical non-vacuity witness
  on `(Measure.poissonLaw ((lam : ℝ≥0∞) • TauCeti.nnvolume)).prod`
  `(Measure.infinitePi symmSignMeasure)`.

## Source correspondence

Formalizes the continuous-time portion of Section 5.4 (`\subsection{Yet another walk}`) of
`arXiv:2510.12038v2`:
* `Section5.tex`, Proposition (`\label{Molchanov}`, `\label{eq:Molchanov}`, lines 291–318):
  `molchanov_memℓp`, `molchanov_eq_exp`, `molchanov_hasDerivAt_schrodinger`,
  `molchanov_schrodinger_pde`, `exists_continuous_molchanov_process`.

## Formalization notes

None. Unlike the discrete-time formula in Section 5.4, the continuous-time Molchanov formula holds
literally for every bounded potential `V : ℤ → ℝ` without commutativity between `M` and `V`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2510_12038

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert ha])

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + (fun ω' ↦ ∑ i ∈ s, f i ω') ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hcongr, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### `ℓ²(ℤ, ℂ)` membership and bounded-function Hamiltonian embedding -/

/-- For every bounded potential `V`, monotone counting process `N`, measurable jump sequence `ξ`,
and initial state `ψ₀ : LatticeL2`, `molchanovSol P N ξ V lam ψ₀ t` belongs to `ℓ²(ℤ, ℂ)`. -/
theorem molchanov_memℓp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ} {lam : ℝ≥0}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (hN_meas : ∀ s, Measurable (N s))
    (hN_mono : ∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω))
    (hξ_meas : ∀ j, Measurable (ξ j))
    (ψ₀ : LatticeL2) (t : ℝ≥0) :
    Memℓp (molchanovSol P N ξ V lam ψ₀ t) 2 := by
  have hcoord_sq (x : ℤ) :
      ‖molchanovSol P N ξ V lam ψ₀ t x‖ ^ 2 ≤
        Real.exp (2 * (lam : ℝ) * (t : ℝ)) * ∫ ω, ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2 ∂P := by
    rw [molchanovSol_def, norm_mul]
    have hexp : ‖Complex.exp (((lam : ℝ) * (t : ℝ) : ℝ) : ℂ)‖ = Real.exp ((lam : ℝ) * (t : ℝ)) := by
      rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [show ((lam : ℝ) : ℂ) * ((t : ℝ) : ℂ) = (((lam : ℝ) * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      hexp, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * ((lam : ℝ) * (t : ℝ)) =
        2 * (lam : ℝ) * (t : ℝ) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
    have hwalk_m : Measurable (fun ω ↦ ctWalk N ξ x t ω) := by
      simp_rw [ctWalk_def]
      have heval : Measurable (fun q : ℕ × (ℕ → ℤˣ) ↦
          x + ∑ k ∈ Finset.range q.1, (q.2 k : ℤ)) :=
        measurable_from_prod_countable_right fun r ↦
          measurable_const.add (Finset.measurable_sum (Finset.range r) fun k _ ↦
            (Measurable.of_discrete (f := (Units.val : ℤˣ → ℤ))).comp (measurable_pi_apply k))
      exact heval.comp ((hN_meas t).prodMk (measurable_pi_iff.mpr hξ_meas))
    have hnorm_int : Integrable (fun ω ↦ ‖ψ₀ (ctWalk N ξ x t ω)‖) P :=
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun y : ℤ ↦ ‖ψ₀ y‖)).comp hwalk_m).aestronglyMeasurable
        ‖ψ₀‖ (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_lp_apply_le ψ₀ _)
    have hsq_int : Integrable (fun ω ↦ ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2) P :=
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun y : ℤ ↦ ‖ψ₀ y‖ ^ 2)).comp hwalk_m).aestronglyMeasurable
        (‖ψ₀‖ ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_lp_apply_le ψ₀ _) 2)
    have hle1 : ‖∫ ω, Complex.I ^ (N t ω) *
        Complex.exp (Complex.I *
          ∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) *
        ψ₀ (ctWalk N ξ x t ω) ∂P‖ ≤ ∫ ω, ‖ψ₀ (ctWalk N ξ x t ω)‖ ∂P := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hnorm_int ?_)
      · exact (Integrable.of_bound
          (aemeasurable_ctMolchanov_integrand hV hN_meas hN_mono hξ_meas ψ₀
            t x).aestronglyMeasurable
          ‖ψ₀‖ (Filter.Eventually.of_forall fun ω ↦
            norm_ctMolchanov_integrand_le N ξ V ψ₀ t x ω)).norm
      · refine Filter.Eventually.of_forall fun ω ↦ ?_
        dsimp only
        rw [norm_I_pow_mul_exp_I_int_mul_eq]
    have hcs : (∫ ω, ‖ψ₀ (ctWalk N ξ x t ω)‖ ∂P) ^ 2 ≤ ∫ ω, ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2 ∂P := by
      have h0 : 0 ≤ ∫ ω, (‖ψ₀ (ctWalk N ξ x t ω)‖ - ∫ ω', ‖ψ₀ (ctWalk N ξ x t ω')‖ ∂P) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      set μ := ∫ ω', ‖ψ₀ (ctWalk N ξ x t ω')‖ ∂P
      have hexp :
          (fun ω ↦ (‖ψ₀ (ctWalk N ξ x t ω)‖ - μ) ^ 2) =
            fun ω ↦ ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2 - (2 * μ) * ‖ψ₀ (ctWalk N ξ x t ω)‖ + μ ^ 2 := by
        ext ω; ring
      have hsub_int : Integrable
          (fun ω ↦ ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2 - (2 * μ) * ‖ψ₀ (ctWalk N ξ x t ω)‖) P :=
        hsq_int.sub (hnorm_int.const_mul (2 * μ))
      rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub hsq_int (hnorm_int.const_mul (2 * μ)), integral_const_mul, integral_const,
        probReal_univ, one_smul] at h0
      nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hcs
  have hsum_int : Summable fun x : ℤ ↦ ∫ ω, ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2 ∂P := by
    let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
    have hD_meas : Measurable (fun ω ↦ ∑ k ∈ Finset.range (N t ω), (ξ k ω : ℤ)) := by
      have heval : Measurable (fun q : ℕ × (ℕ → ℤˣ) ↦ ∑ k ∈ Finset.range q.1, (q.2 k : ℤ)) :=
        measurable_from_prod_countable_right fun r ↦
          Finset.measurable_sum (Finset.range r) fun k _ ↦
            (Measurable.of_discrete (f := (Units.val : ℤˣ → ℤ))).comp (measurable_pi_apply k)
      exact heval.comp ((hN_meas t).prodMk (measurable_pi_iff.mpr hξ_meas))
    refine summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (c := ‖ψ₀‖ ^ 2) fun s ↦ ?_
    have hint_x (x : ℤ) : Integrable (fun ω ↦ ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2) P := by
      simp_rw [ctWalk_def]
      exact Integrable.of_bound
        ((Measurable.of_discrete (f := fun d : ℤ ↦ ‖ψ₀ (x + d)‖ ^ 2)).comp
          hD_meas).aestronglyMeasurable
        (‖ψ₀‖ ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_lp_apply_le ψ₀ _) 2)
    rw [← integral_sum_finset s (fun x _ ↦ hint_x x)]
    calc
      ∫ ω, ∑ x ∈ s, ‖ψ₀ (ctWalk N ξ x t ω)‖ ^ 2 ∂P ≤ ∫ _ : Ω, ‖ψ₀‖ ^ 2 ∂P := by
        refine integral_mono (integrable_sum_finset s fun x _ ↦ hint_x x) (integrable_const _)
          fun ω ↦ ?_
        rw [norm_sq_eq_tsum_latticeL2]
        simp_rw [ctWalk_def]
        have heq : ∑' x : ℤ, ‖ψ₀ (x + ∑ k ∈ Finset.range (N t ω), (ξ k ω : ℤ))‖ ^ 2 =
            ∑' x : ℤ, ‖ψ₀ x‖ ^ 2 :=
          (Equiv.addRight (∑ k ∈ Finset.range (N t ω), (ξ k ω : ℤ))).tsum_eq
            (fun y : ℤ ↦ ‖ψ₀ y‖ ^ 2)
        rw [← heq]
        exact (summable_norm_sq_latticeL2 ψ₀).comp_injective
          (add_left_injective _)|>.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
      _ = ‖ψ₀‖ ^ 2 := by simp
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcoord_sq (hsum_int.mul_left _)

private noncomputable def latticeL2ToBounded : LatticeL2 →L[ℂ] (ℤ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ BoundedContinuousFunction.mkOfBound
        ⟨fun y ↦ ψ y, continuous_of_discreteTopology⟩ (2 * ‖ψ‖) (fun y z ↦ by
          rw [dist_eq_norm, ContinuousMap.coe_mk]
          exact (norm_sub_le _ _).trans
            (by linarith [norm_lp_apply_le ψ y, norm_lp_apply_le ψ z]))
      map_add' := fun _ _ ↦ by ext y; rfl
      map_smul' := fun _ _ ↦ by ext y; rfl }
    1 (fun ψ ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro y; exact norm_lp_apply_le ψ y)

@[simp]
private lemma latticeL2ToBounded_apply (ψ : LatticeL2) (y : ℤ) :
    latticeL2ToBounded ψ y = ψ y := rfl

private noncomputable def boundedHamiltonian (V : ℤ → ℝ) (lam : ℝ≥0) {B : ℝ}
    (hB : ∀ y, |V y| ≤ B) (hB0 : 0 ≤ B) : (ℤ →ᵇ ℂ) →L[ℂ] (ℤ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun y ↦ (lam : ℂ) * ((1 / 2 : ℂ) * (f (y - 1) + f (y + 1))) + (V y : ℂ) * f y,
            continuous_of_discreteTopology⟩
          (2 * (((lam : ℝ) + B) * ‖f‖)) (fun y z ↦ by
            rw [dist_eq_norm, ContinuousMap.coe_mk]
            have hpt (w : ℤ) :
                ‖(lam : ℂ) * ((1 / 2 : ℂ) * (f (w - 1) + f (w + 1))) + (V w : ℂ) * f w‖ ≤
                  ((lam : ℝ) + B) * ‖f‖ := by
              refine (norm_add_le _ _).trans ?_
              have h1 : ‖(lam : ℂ) * ((1 / 2 : ℂ) * (f (w - 1) + f (w + 1)))‖ ≤
                  (lam : ℝ) * ‖f‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg lam.coe_nonneg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
                have hadd : ‖f (w - 1) + f (w + 1)‖ ≤ 2 * ‖f‖ :=
                  (norm_add_le _ _).trans (by
                    linarith [f.norm_coe_le_norm (w - 1), f.norm_coe_le_norm (w + 1)])
                nlinarith [lam.coe_nonneg]
              have h2 : ‖(V w : ℂ) * f w‖ ≤ B * ‖f‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul (hB w) (f.norm_coe_le_norm w) (norm_nonneg _) hB0
              linarith
            exact (norm_sub_le _ _).trans (by linarith [hpt y, hpt z]))
      map_add' := fun f g ↦ by ext y; simp; ring
      map_smul' := fun c f ↦ by ext y; simp; ring }
    ((lam : ℝ) + B) (fun f ↦ by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro y
      change ‖(lam : ℂ) * ((1 / 2 : ℂ) * (f (y - 1) + f (y + 1))) + (V y : ℂ) * f y‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(lam : ℂ) * ((1 / 2 : ℂ) * (f (y - 1) + f (y + 1)))‖ ≤ (lam : ℝ) * ‖f‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg lam.coe_nonneg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hadd : ‖f (y - 1) + f (y + 1)‖ ≤ 2 * ‖f‖ :=
          (norm_add_le _ _).trans (by
            linarith [f.norm_coe_le_norm (y - 1), f.norm_coe_le_norm (y + 1)])
        nlinarith [lam.coe_nonneg]
      have h2 : ‖(V y : ℂ) * f y‖ ≤ B * ‖f‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hB y) (f.norm_coe_le_norm y) (norm_nonneg _) hB0
      linarith)

@[simp]
private lemma boundedHamiltonian_apply (V : ℤ → ℝ) (lam : ℝ≥0) {B : ℝ}
    (hB : ∀ y, |V y| ≤ B) (hB0 : 0 ≤ B) (f : ℤ →ᵇ ℂ) (y : ℤ) :
    boundedHamiltonian V lam hB hB0 f y =
      (lam : ℂ) * ((1 / 2 : ℂ) * (f (y - 1) + f (y + 1))) + (V y : ℂ) * f y := rfl

private lemma norm_boundedHamiltonian_apply_le (V : ℤ → ℝ) (lam : ℝ≥0) {B : ℝ}
    (hB : ∀ y, |V y| ≤ B) (hB0 : 0 ≤ B) (f : ℤ →ᵇ ℂ) :
    ‖boundedHamiltonian V lam hB hB0 f‖ ≤ ((lam : ℝ) + B) * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm (boundedHamiltonian V lam hB hB0) f).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))

/-! ### Grönwall uniqueness and Schrödinger PDE -/

/-- Continuous-time Molchanov formula: for every bounded potential `V`, rate `lam : ℝ≥0`,
initial state `ψ₀ : LatticeL2`, time `t : ℝ≥0`, and site `x : ℤ`, the probabilistic
representation `molchanovSol` equals `(schrodingerPropagator V hV lam t ψ₀) x`. -/
theorem molchanov_eq_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ} {lam : ℝ≥0}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (hN_meas : ∀ s, Measurable (N s))
    (hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω))
    (hN_indep : HasIndepIncrements N P)
    (hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P)
    (hNξ : IndepFun (fun ω s ↦ N s ω) (fun ω j ↦ ξ j ω) P)
    (ψ₀ : LatticeL2) (t : ℝ≥0) (x : ℤ) :
    molchanovSol P N ξ V lam ψ₀ t x =
      schrodingerPropagator V hV lam (t : ℝ) ψ₀ x := by
  obtain ⟨C₀, hC₀⟩ := id hV
  let B : ℝ := max C₀ 0
  have hB : ∀ y, |V y| ≤ B := fun y ↦ (hC₀ y).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  let T : ℝ := (t : ℝ) + 1
  let u : ℝ → (ℤ →ᵇ ℂ) := fun s ↦
    latticeL2ToBounded ⟨molchanovSol P N ξ V lam ψ₀ s.toNNReal,
      molchanov_memℓp hV hN_meas hN_mono hξ_meas ψ₀ s.toNNReal⟩
  let v : ℝ → (ℤ →ᵇ ℂ) := fun s ↦ latticeL2ToBounded (schrodingerPropagator V hV lam s ψ₀)
  have hu_apply (s : ℝ) (y : ℤ) : u s y = molchanovSol P N ξ V lam ψ₀ s.toNNReal y := rfl
  have hv_apply (s : ℝ) (y : ℤ) : v s y = schrodingerPropagator V hV lam s ψ₀ y := rfl
  have hu_step (s : ℝ) (hs : 0 ≤ s) (h : ℝ) (hh : 0 ≤ h) :
      ‖u (s + h) - u s - (h : ℝ) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s))‖ ≤
        (Real.exp ((lam : ℝ) * s) * ‖ψ₀‖) *
          (B ^ 2 + (lam : ℝ) * B + (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * h)) *
          h ^ 2 := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro y
    have hnn_add : (s + h).toNNReal = s.toNNReal + h.toNNReal := NNReal.coe_injective <| by
      rw [Real.coe_toNNReal _ (add_nonneg hs hh), NNReal.coe_add,
        Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hh]
    have hpt := molchanovSol_step_expansion hV hN_meas hN_zero hN_mono hN_indep hN_law
      hξ_meas hξ_indep hξ_law hNξ ψ₀ s.toNNReal h.toNNReal y hB hB0
    have hrew : (u (s + h) - u s -
        (h : ℝ) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s))) y =
        molchanovSol P N ξ V lam ψ₀ (s.toNNReal + h.toNNReal) y -
          molchanovSol P N ξ V lam ψ₀ s.toNNReal y -
          Complex.I * (h.toNNReal : ℂ) *
            ((lam : ℂ) * ((1 / 2 : ℂ) *
              (molchanovSol P N ξ V lam ψ₀ s.toNNReal (y - 1) +
                molchanovSol P N ξ V lam ψ₀ s.toNNReal (y + 1))) +
              (V y : ℂ) * molchanovSol P N ξ V lam ψ₀ s.toNNReal y) := by
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, hu_apply, boundedHamiltonian_apply, hnn_add, Real.coe_toNNReal _ hh]
      ring
    rw [hrew]
    simpa only [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hh] using hpt
  have hu_deriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt u (Complex.I • boundedHamiltonian V lam hB hB0 (u s)) (Set.Ici s) s := by
    have h_ioi : Set.Ici s \ {s} = Set.Ioi s := by ext r; simp [lt_iff_le_and_ne]
    rw [hasDerivWithinAt_iff_tendsto_slope, h_ioi]
    have hslope_le : ∀ᶠ r in 𝓝[>] s,
        ‖slope u s r - Complex.I • boundedHamiltonian V lam hB hB0 (u s)‖ ≤
          (Real.exp ((lam : ℝ) * s) * ‖ψ₀‖) *
            (B ^ 2 + (lam : ℝ) * B + (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * 1)) *
            (r - s) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one s)] with r hr
      have hh_pos : 0 < r - s := sub_pos.mpr hr.1
      have hh_le1 : r - s ≤ 1 := by linarith [hr.2]
      have hsub : slope u s r - Complex.I • boundedHamiltonian V lam hB hB0 (u s) =
          (r - s)⁻¹ • (u (s + (r - s)) - u s -
            (r - s) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s))) := by
        ext y
        simp only [slope_def_module, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
          Pi.smul_apply, Complex.real_smul, smul_eq_mul, add_sub_cancel]
        have hne_c : (r : ℂ) - (s : ℂ) ≠ 0 := by exact_mod_cast hh_pos.ne'
        push_cast
        field_simp [hne_c]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
      have h1 := hu_step s hs (r - s) hh_pos.le
      have hexp_le : Real.exp ((lam : ℝ) * (r - s)) ≤ Real.exp ((lam : ℝ) * 1) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_le1 lam.coe_nonneg)
      calc (r - s)⁻¹ *
              ‖u (s + (r - s)) - u s -
                (r - s) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s))‖
          ≤ (r - s)⁻¹ * ((Real.exp ((lam : ℝ) * s) * ‖ψ₀‖) *
              (B ^ 2 + (lam : ℝ) * B +
                (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * (r - s))) *
              (r - s) ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
        _ = (Real.exp ((lam : ℝ) * s) * ‖ψ₀‖) *
              (B ^ 2 + (lam : ℝ) * B +
                (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * (r - s))) *
              (r - s) := by field_simp [hh_pos.ne']
        _ ≤ _ := by gcongr
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hslope_le ?_
    have h0 : Tendsto (fun r : ℝ ↦ r - s) (𝓝[>] s) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r - s) := continuous_id.sub continuous_const
      simpa [sub_self] using (hc.tendsto s).mono_left nhdsWithin_le_nhds
    simpa [mul_zero] using h0.const_mul _
  let K_lip : ℝ := (Real.exp ((lam : ℝ) * T) * ‖ψ₀‖) *
    ((B ^ 2 + (lam : ℝ) * B + (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * T)) * T +
      ((lam : ℝ) + B))
  have hK_lip_nn : 0 ≤ K_lip := by dsimp only [K_lip]; positivity
  have hu_lip : ∀ s₁ ∈ Set.Icc (0 : ℝ) T, ∀ s₂ ∈ Set.Icc (0 : ℝ) T, s₁ ≤ s₂ →
      ‖u s₂ - u s₁‖ ≤ K_lip * (s₂ - s₁) := by
    intro s₁ hs₁ s₂ hs₂ hle
    have hh0 : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hle
    have hhT : s₂ - s₁ ≤ T := by linarith [hs₁.1, hs₂.2]
    have h1 := hu_step s₁ hs₁.1 (s₂ - s₁) hh0
    rw [add_sub_cancel] at h1
    have hu_norm : ‖u s₁‖ ≤ Real.exp ((lam : ℝ) * T) * ‖ψ₀‖ := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro y
      rw [hu_apply, molchanovSol_def, norm_mul]
      have hexp : ‖Complex.exp (((lam : ℝ) * (s₁.toNNReal : ℝ) : ℝ) : ℂ)‖ =
          Real.exp ((lam : ℝ) * s₁) := by
        rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Real.coe_toNNReal _ hs₁.1]
      rw [show ((lam : ℝ) : ℂ) * ((s₁.toNNReal : ℝ) : ℂ) =
          (((lam : ℝ) * (s₁.toNNReal : ℝ) : ℝ) : ℂ) by push_cast; rfl, hexp]
      have hint_le : ‖∫ ω, Complex.I ^ (N s₁.toNNReal ω) *
          Complex.exp (Complex.I *
            ∫ s in (0 : ℝ)..(s₁.toNNReal : ℝ), (V (ctWalk N ξ y s.toNNReal ω) : ℂ)) *
          ψ₀ (ctWalk N ξ y s₁.toNNReal ω) ∂P‖ ≤ ‖ψ₀‖ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ ω, ‖_‖ ∂P ≤ ∫ _ : Ω, ‖ψ₀‖ ∂P :=
              integral_mono_ae
                (Integrable.of_bound
                  (aemeasurable_ctMolchanov_integrand hV hN_meas hN_mono hξ_meas ψ₀
                    s₁.toNNReal y).aestronglyMeasurable
                  ‖ψ₀‖ (Filter.Eventually.of_forall fun ω ↦
                    norm_ctMolchanov_integrand_le N ξ V ψ₀ s₁.toNNReal y ω)).norm
                (integrable_const _)
                (Filter.Eventually.of_forall fun ω ↦
                  norm_ctMolchanov_integrand_le N ξ V ψ₀ s₁.toNNReal y ω)
          _ = ‖ψ₀‖ := by simp
      calc Real.exp ((lam : ℝ) * s₁) * ‖_‖ ≤ Real.exp ((lam : ℝ) * s₁) * ‖ψ₀‖ :=
            mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
        _ ≤ Real.exp ((lam : ℝ) * T) * ‖ψ₀‖ :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs₁.2 lam.coe_nonneg))
              (norm_nonneg _)
    have hH_le : ‖(s₂ - s₁) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s₁))‖ ≤
        (Real.exp ((lam : ℝ) * T) * ‖ψ₀‖) * ((lam : ℝ) + B) * (s₂ - s₁) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh0, norm_smul, Complex.norm_I, one_mul]
      have hHop := norm_boundedHamiltonian_apply_le V lam hB hB0 (u s₁)
      calc (s₂ - s₁) * ‖boundedHamiltonian V lam hB hB0 (u s₁)‖
          ≤ (s₂ - s₁) * (((lam : ℝ) + B) * (Real.exp ((lam : ℝ) * T) * ‖ψ₀‖)) :=
            mul_le_mul_of_nonneg_left
              (hHop.trans (mul_le_mul_of_nonneg_left hu_norm (by positivity))) hh0
        _ = (Real.exp ((lam : ℝ) * T) * ‖ψ₀‖) * ((lam : ℝ) + B) * (s₂ - s₁) := by ring
    have hsplit_norm : ‖u s₂ - u s₁‖ ≤
        ‖u s₂ - u s₁ - (s₂ - s₁) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s₁))‖ +
          ‖(s₂ - s₁) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s₁))‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (u s₂ - u s₁ - (s₂ - s₁) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s₁)))
        ((s₂ - s₁) • (Complex.I • boundedHamiltonian V lam hB hB0 (u s₁)))
    have hquad_le :
        (Real.exp ((lam : ℝ) * s₁) * ‖ψ₀‖) *
          (B ^ 2 + (lam : ℝ) * B +
            (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * (s₂ - s₁))) *
          (s₂ - s₁) ^ 2 ≤
        (Real.exp ((lam : ℝ) * T) * ‖ψ₀‖) *
          ((B ^ 2 + (lam : ℝ) * B + (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * T)) * T) *
          (s₂ - s₁) := by
      have hsq : (s₂ - s₁) ^ 2 ≤ T * (s₂ - s₁) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hhT hh0
      have he1 : Real.exp ((lam : ℝ) * s₁) ≤ Real.exp ((lam : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs₁.2 lam.coe_nonneg)
      have he2 : Real.exp ((lam : ℝ) * (s₂ - s₁)) ≤ Real.exp ((lam : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhT lam.coe_nonneg)
      calc (Real.exp ((lam : ℝ) * s₁) * ‖ψ₀‖) *
              (B ^ 2 + (lam : ℝ) * B +
                (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * (s₂ - s₁))) *
              (s₂ - s₁) ^ 2
          ≤ (Real.exp ((lam : ℝ) * T) * ‖ψ₀‖) *
              (B ^ 2 + (lam : ℝ) * B + (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * T)) *
              (T * (s₂ - s₁)) := by gcongr
        _ = _ := by ring
    dsimp only [K_lip]
    linarith [hsplit_norm, h1, hquad_le, hH_le]
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := by
    have hL : LipschitzOnWith (Real.toNNReal K_lip) u (Set.Icc 0 T) := by
      rw [lipschitzOnWith_iff_norm_sub_le]
      intro s₁ hs₁ s₂ hs₂
      rw [Real.coe_toNNReal _ hK_lip_nn]
      rcases le_total s₁ s₂ with hle | hle
      · rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact hu_lip s₁ hs₁ s₂ hs₂ hle
      · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hu_lip s₂ hs₂ s₁ hs₁ hle
    exact hL.continuousOn
  have hv_deriv (s : ℝ) :
      HasDerivWithinAt v (Complex.I • boundedHamiltonian V lam hB hB0 (v s)) (Set.Ici s) s := by
    have h1 := ((latticeL2ToBounded.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_schrodingerPropagator V hV lam ψ₀ s)).hasDerivWithinAt (s := Set.Ici s)
    refine h1.congr_deriv ?_
    ext y
    change Complex.I * schrodingerHamiltonian V hV lam (schrodingerPropagator V hV lam s ψ₀) y =
      Complex.I * boundedHamiltonian V lam hB hB0 (v s) y
    rw [schrodingerHamiltonian_apply, boundedHamiltonian_apply, hv_apply, hv_apply, hv_apply]
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    (latticeL2ToBounded.continuous.comp (continuous_schrodingerPropagator V hV lam ψ₀)).continuousOn
  have h0_eq : u 0 - v 0 = 0 := by
    ext y
    change u 0 y - v 0 y = 0
    rw [hu_apply, hv_apply, Real.toNNReal_zero, molchanovSol_zero hN_zero,
      schrodingerPropagator_zero]
    exact sub_self (ψ₀ y)
  have hgron := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s ↦ u s - v s)
    (f' := fun s ↦ Complex.I • boundedHamiltonian V lam hB hB0 (u s - v s))
    (K := (lam : ℝ) + B) (a := 0) (b := T)
    (hu_cont.sub hv_cont)
    (fun s hs ↦ by
      have hsub := (hu_deriv s hs.1).sub (hv_deriv s)
      refine hsub.congr_deriv ?_
      rw [map_sub, smul_sub])
    h0_eq
    (fun s _ ↦ by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact norm_boundedHamiltonian_apply_le V lam hB hB0 (u s - v s))
    (t : ℝ) ⟨t.coe_nonneg, by dsimp only [T]; linarith⟩
  have hsub0 : (u (t : ℝ) - v (t : ℝ)) x = 0 := congrArg (fun f : ℤ →ᵇ ℂ ↦ f x) hgron
  have heq_t : u (t : ℝ) x = v (t : ℝ) x := sub_eq_zero.mp hsub0
  rw [hu_apply, hv_apply, Real.toNNReal_coe] at heq_t
  exact heq_t

/-- Differentiability of `t ↦ molchanovSol P N ξ V lam ψ₀ t.toNNReal x` at every `t > 0`, with
time derivative `i * (λ (M ψ(t)) x + V(x) ψ(t, x))`. -/
theorem molchanov_hasDerivAt_schrodinger {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ} {lam : ℝ≥0}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (hN_meas : ∀ s, Measurable (N s))
    (hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω))
    (hN_indep : HasIndepIncrements N P)
    (hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P)
    (hNξ : IndepFun (fun ω s ↦ N s ω) (fun ω j ↦ ξ j ω) P)
    (ψ₀ : LatticeL2) {t : ℝ} (ht : 0 < t) (x : ℤ) :
    HasDerivAt (fun s : ℝ ↦ molchanovSol P N ξ V lam ψ₀ s.toNNReal x)
      (Complex.I *
        ((lam : ℂ) * ((1 / 2 : ℂ) *
            (molchanovSol P N ξ V lam ψ₀ t.toNNReal (x - 1) +
              molchanovSol P N ξ V lam ψ₀ t.toNNReal (x + 1))) +
          (V x : ℂ) * molchanovSol P N ξ V lam ψ₀ t.toNNReal x)) t := by
  have heq : ∀ s : ℝ, 0 ≤ s →
      molchanovSol P N ξ V lam ψ₀ s.toNNReal x =
        schrodingerPropagator V hV lam s ψ₀ x := fun s hs ↦ by
    simpa [Real.coe_toNNReal _ hs] using
      molchanov_eq_exp hV hN_meas hN_zero hN_mono hN_indep hN_law hξ_meas hξ_indep hξ_law hNξ
        ψ₀ s.toNNReal x
  have hev : (fun s : ℝ ↦ molchanovSol P N ξ V lam ψ₀ s.toNNReal x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ schrodingerPropagator V hV lam s ψ₀ x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact heq s (le_of_lt hs)
  have hd := (hasDerivAt_schrodingerPropagator_apply V hV lam ψ₀ t x).congr_of_eventuallyEq hev
  have hxm1 : molchanovSol P N ξ V lam ψ₀ t.toNNReal (x - 1) =
      schrodingerPropagator V hV lam t ψ₀ (x - 1) := by
    simpa [Real.coe_toNNReal _ ht.le] using
      molchanov_eq_exp hV hN_meas hN_zero hN_mono hN_indep hN_law hξ_meas hξ_indep hξ_law hNξ
        ψ₀ t.toNNReal (x - 1)
  have hxp1 : molchanovSol P N ξ V lam ψ₀ t.toNNReal (x + 1) =
      schrodingerPropagator V hV lam t ψ₀ (x + 1) := by
    simpa [Real.coe_toNNReal _ ht.le] using
      molchanov_eq_exp hV hN_meas hN_zero hN_mono hN_indep hN_law hξ_meas hξ_indep hξ_law hNξ
        ψ₀ t.toNNReal (x + 1)
  rw [hxm1, hxp1, heq t ht.le]
  exact hd

/-- Discrete-space Schrödinger equation `i ∂_t ψ(t, x) = -(λ (M ψ(t)) x + V(x) ψ(t, x))` for the
continuous-time Molchanov representation at every `t > 0`. -/
theorem molchanov_schrodinger_pde {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ} {lam : ℝ≥0}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (hN_meas : ∀ s, Measurable (N s))
    (hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω))
    (hN_indep : HasIndepIncrements N P)
    (hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P)
    (hNξ : IndepFun (fun ω s ↦ N s ω) (fun ω j ↦ ξ j ω) P)
    (ψ₀ : LatticeL2) {t : ℝ} (ht : 0 < t) (x : ℤ) :
    Complex.I * deriv (fun s : ℝ ↦ molchanovSol P N ξ V lam ψ₀ s.toNNReal x) t =
      -((lam : ℂ) * ((1 / 2 : ℂ) *
          (molchanovSol P N ξ V lam ψ₀ t.toNNReal (x - 1) +
            molchanovSol P N ξ V lam ψ₀ t.toNNReal (x + 1))) +
        (V x : ℂ) * molchanovSol P N ξ V lam ψ₀ t.toNNReal x) := by
  rw [(molchanov_hasDerivAt_schrodinger hV hN_meas hN_zero hN_mono hN_indep hN_law
    hξ_meas hξ_indep hξ_law hNξ ψ₀ ht x).deriv, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-! ### Canonical non-vacuity witness for the continuous-time Molchanov process -/

/-- For every rate `lam : ℝ≥0`, the product probability space
`(Measure.poissonLaw ((lam : ℝ≥0∞) • TauCeti.nnvolume)) × (Measure.infinitePi symmSignMeasure)`
jointly realizes a rate-`lam` Poisson counting process `N` and an independent i.i.d. symmetric
`±1` jump sequence `ξ` satisfying all hypotheses of `molchanov_eq_exp`. -/
theorem exists_continuous_molchanov_process (lam : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ),
      (∀ s, Measurable (N s)) ∧
      (∀ᵐ ω ∂P, N 0 ω = 0) ∧
      (∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω)) ∧
      HasIndepIncrements N P ∧
      (∀ s t, s ≤ t → HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P) ∧
      (∀ j, Measurable (ξ j)) ∧
      iIndepFun ξ P ∧
      (∀ j, HasLaw (ξ j) symmSignMeasure P) ∧
      IndepFun (fun ω s ↦ N s ω) (fun ω j ↦ ξ j ω) P := by
  let Λ : Measure ℝ≥0 := (lam : ℝ≥0∞) • TauCeti.nnvolume
  have : IsLocallyFiniteMeasure Λ :=
    TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  let μM : Measure (Measure ℝ≥0) := Measure.poissonLaw Λ
  let μξ : Measure (ℕ → ℤˣ) := Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)
  let P : Measure (Measure ℝ≥0 × (ℕ → ℤˣ)) := μM.prod μξ
  have hfst : MeasurePreserving Prod.fst P μM := MeasureTheory.measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P μξ := MeasureTheory.measurePreserving_snd
  have hPRM : TauCeti.Probability.IsPoissonRandomMeasure P Prod.fst Λ := by
    refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_fst
      fun f hf ↦ ?_
    have hmap := Measure.laplaceFunctional_map P (N := id) measurable_fst measurable_id hf
    dsimp only [Function.id_comp] at hmap
    rw [← hmap, hfst.map_eq]
    exact Measure.laplaceFunctional_poissonLaw Λ hf
  let N : ℝ≥0 → (Measure ℝ≥0 × (ℕ → ℤˣ)) → ℕ := fun s ω ↦ ⌊(ω.1 (Set.Ioc 0 s)).toNNReal⌋₊
  let ξ : ℕ → (Measure ℝ≥0 × (ℕ → ℤˣ)) → ℤˣ := fun j ω ↦ ω.2 j
  have hN_meas : ∀ s, Measurable (N s) := fun s ↦ hPRM.measurable_nat_count s
  have hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0 := Filter.Eventually.of_forall fun ω ↦ by simp [N]
  have hN_mono : ∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω) := hPRM.ae_monotone_nat_count
  have hN_indep : HasIndepIncrements N P := hPRM.hasIndepIncrements_nat_count
  have hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P :=
    fun _ _ hst ↦ hPRM.hasLaw_nat_count_sub_smul_nnvolume hst
  have hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P := fun j ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ symmSignMeasure) j).comp hsnd).hasLaw
  have hξ_indep : iIndepFun ξ P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hξ_meas]
    have hf : (fun ω : Measure ℝ≥0 × (ℕ → ℤˣ) ↦ fun j ↦ ξ j ω) = Prod.snd := rfl
    rw [hf, hsnd.map_eq]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hξ_law j).map_eq.symm)
  have hfst_snd : IndepFun (Prod.fst : Measure ℝ≥0 × (ℕ → ℤˣ) → Measure ℝ≥0) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hid : (fun ω : Measure ℝ≥0 × (ℕ → ℤˣ) ↦ (ω.1, ω.2)) = id := rfl
    rw [hid, Measure.map_id, hfst.map_eq, hsnd.map_eq]
  have hfloor_m : Measurable (Nat.floor : ℝ≥0 → ℕ) :=
    Monotone.measurable fun _ _ h ↦ Nat.floor_mono h
  have hNξ : IndepFun (fun ω s ↦ N s ω) (fun ω j ↦ ξ j ω) P :=
    hfst_snd.comp
      (measurable_pi_iff.mpr fun s ↦
        hfloor_m.comp ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal))
      measurable_id
  exact ⟨Measure ℝ≥0 × (ℕ → ℤˣ), inferInstance, P, inferInstance, N, ξ,
    hN_meas, hN_zero, hN_mono, hN_indep, hN_law, hξ_meas, hξ_indep, hξ_law, hNξ⟩

end Papers.arxiv_2510_12038
