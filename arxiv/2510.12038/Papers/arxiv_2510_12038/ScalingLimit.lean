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

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2510_12038.SkorokhodCoupling

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Process.Poisson.Shift
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Hyperbolic Quantum Scaling Limit and Continuous-Time Feynman Representation

This file formalizes the rescaled initial quantum states from `C₀(ℝ, ℂ)` profiles, the
continuous-time Feynman expectation `quantumScalingSol` driven by a càdlàg Poisson process and its
integrated telegraph process, law-independence across realizations, vanishing at spatial infinity,
the Markov semigroup shift identity, and the hyperbolic scaling limit of the homogeneous rotation
quantum walk as `ε → 0⁺`. It also provides a polynomial-decay `ℓ²`-summability criterion, the
concrete exponential-profile witness `exp(-|y|/2) / 2`, and a `C₀(ℝ, ℂ)` counterexample whose unit
lattice sampling is not square-summable.

## Main declarations

* `Papers.«arxiv-2510.12038».rescaledInitFun`, `Papers.«arxiv-2510.12038».rescaledInitState`:
  rescaled lattice sampling `(x, z) ↦ f z (ε * x)` and bundled state in `StateSpace`.
* `Papers.«arxiv-2510.12038».memℓp_rescaledInitFun_of_le_one_add_abs`: `O((1 + |y|)⁻¹)` decay
  implies `Memℓp (rescaledInitFun f ε) 2` for every `0 < ε`.
* `Papers.«arxiv-2510.12038».telegraphExampleC0`,
  `Papers.«arxiv-2510.12038».memℓp_rescaledInitFun_telegraphExampleC0`: concrete `C₀(ℝ, ℂ)` profile
  `y ↦ exp(-|y| / 2) / 2` with `ℓ²` lattice samplings at all `0 < ε`.
* `Papers.«arxiv-2510.12038».slowDecayC0`,
  `Papers.«arxiv-2510.12038».not_memℓp_rescaledInitFun_slowDecayC0`: `C₀(ℝ, ℂ)` profile
  `y ↦ (√(1 + |y|))⁻¹` whose lattice sampling at `ε = 1` fails to lie in `ℓ²(ℤ × ℤˣ)`.
* `Papers.«arxiv-2510.12038».quantumScalingSol`,
  `Papers.«arxiv-2510.12038».quantumScalingSol_eq_of_isCadlagPoissonProcess`,
  `Papers.«arxiv-2510.12038».tendsto_quantumScalingSol_cocompact`,
  `Papers.«arxiv-2510.12038».quantumScalingSol_add`: continuous-time Feynman formula, uniqueness of
  law, spatial decay at `±∞`, and Markov shift identity.
* `Papers.«arxiv-2510.12038».tendsto_quantum_scaling_limit`: pointwise convergence of the rescaled
  discrete-time rotation quantum walk to `quantumScalingSol` as `ε → 0⁺`.

## Source correspondence

Formalizes Theorem 4.2, Remark 4.6's initial profile, and intermediate identities `(4.8)` and
`(4.9)` in Section 4 of `arXiv:2510.12038v2`:
* Section 4, Theorem (`\label{thm: quantum_scaling_limit}`,
  `\label{eqns: scaling_quantum_expectation}`, `Section4.tex`, lines 38–60): `rescaledInitFun`,
  `rescaledInitState`, `quantumScalingSol`, `tendsto_quantum_scaling_limit`,
  `memℓp_rescaledInitFun_of_le_one_add_abs`.
* Section 4, Proposition proof identities (`\label{eqns: pde_proof_1}`, `\label{eqns: pde_proof_2}`,
  `\label{limits}`, `Section4.tex`, lines 85–99 and 125–128): `quantumScalingSol_add`,
  `tendsto_quantumScalingSol_cocompact`.
* Section 4, Remark (`\label{eq: MonteCalro2}`, `Section4.tex`, lines 171–176):
  `telegraphExampleC0`, `memℓp_rescaledInitFun_telegraphExampleC0`.

## Formalization notes

In `Section4.tex` lines 39–42 (`\label{thm: quantum_scaling_limit}`), assuming only
`f(\cdot, \pm 1) \in C_0(\R)` does not by itself imply `\psi_0^\epsilon(x, z) = f(\epsilon x, z)`
belongs to `\ell^2(\Z \times \{\pm 1\})`: `slowDecayC0` (`y \mapsto (1 + |y|)^{-1/2}`) belongs to
`C_0(\R, \C)` while `not_memℓp_rescaledInitFun_slowDecayC0` shows `\psi_0^1 \notin \ell^2`. The
theorem `tendsto_quantum_scaling_limit` therefore takes the explicit `ℓ²`-membership hypothesis
`∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2` that the source text asserts on line 40. Also, in
`Section4.tex` line 36, `\lfloor n / \epsilon \rfloor` is a typographical slip for
`\lfloor t / \epsilon \rfloor` as written in line 45.
-/

public section

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace Papers.arxiv_2510_12038

/-! ### Rescaled `C₀(ℝ, ℂ)` initial states, decay criteria, and `ℓ²` counterexample -/

/-- Rescaled lattice-chirality sampling `(x, z) ↦ f z (ε * x)` of a chirality-indexed `C₀(ℝ, ℂ)`
profile `f`. -/
def rescaledInitFun (f : ℤˣ → C₀(ℝ, ℂ)) (ε : ℝ) (p : ℤ × ℤˣ) : ℂ := f p.2 (ε * (p.1 : ℝ))

theorem rescaledInitFun_def (f : ℤˣ → C₀(ℝ, ℂ)) (ε : ℝ) (p : ℤ × ℤˣ) :
    rescaledInitFun f ε p = f p.2 (ε * (p.1 : ℝ)) := by rfl

/-- Bundled quantum state `ψ_0^ε ∈ StateSpace` obtained by sampling `f : ℤˣ → C₀(ℝ, ℂ)` on the
lattice `ε ℤ` under square-summability `hℓ2`. -/
noncomputable def rescaledInitState (f : ℤˣ → C₀(ℝ, ℂ)) (ε : ℝ)
    (hℓ2 : Memℓp (rescaledInitFun f ε) 2) : StateSpace := ⟨rescaledInitFun f ε, hℓ2⟩

@[simp] theorem rescaledInitState_apply (f : ℤˣ → C₀(ℝ, ℂ)) (ε : ℝ)
    (hℓ2 : Memℓp (rescaledInitFun f ε) 2) (x : ℤ) (z : ℤˣ) :
    rescaledInitState f ε hℓ2 (x, z) = f z (ε * (x : ℝ)) := by rfl

/-- Any `C₀(ℝ, ℂ)` profile bounded by `C / (1 + |y|)` yields an `ℓ²(ℤ × ℤˣ)` rescaled lattice state
for every `0 < ε`. -/
theorem memℓp_rescaledInitFun_of_le_one_add_abs {f : ℤˣ → C₀(ℝ, ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z y, ‖f z y‖ ≤ C / (1 + |y|)) {ε : ℝ} (hε : 0 < ε) :
    Memℓp (rescaledInitFun f ε) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h1d : ∀ z : ℤˣ, Summable fun x : ℤ ↦ ‖f z (ε * (x : ℝ))‖ ^ 2 := fun z ↦ by
    have hnat : ∀ s : ℝ, |s| = 1 →
        Summable fun n : ℕ ↦ ‖f z (ε * (s * (n : ℝ)))‖ ^ 2 := fun s hs ↦ by
      rw [← summable_nat_add_iff 1]
      have hp : Summable fun n : ℕ ↦ ((C / ε) ^ 2) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        ((summable_nat_add_iff 1).mpr
          (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left ((C / ε) ^ 2)
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hp
      have habs : |ε * (s * ((n + 1 : ℕ) : ℝ))| = ε * ((n + 1 : ℕ) : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos hε, hs, one_mul, abs_of_pos (by positivity)]
      have hle := hf z (ε * (s * ((n + 1 : ℕ) : ℝ))); rw [habs] at hle
      have h1 : ‖f z (ε * (s * ((n + 1 : ℕ) : ℝ)))‖ ≤ (C / ε) / ((n + 1 : ℕ) : ℝ) := by
        refine hle.trans ?_
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) hC
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by rw [div_pow, div_eq_mul_inv])
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hnat 1 (by norm_num), by simpa [mul_neg] using hnat (-1) (by norm_num)⟩
  refine (summable_prod_of_nonneg (f := fun p : ℤ × ℤˣ ↦ ‖rescaledInitFun f ε p‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  exact ((h1d 1).add (h1d (-1))).congr fun x ↦ by rw [tsum_fintype, sum_unitsInt]; rfl

/-- Concrete `C₀(ℝ, ℂ)` initial profile `f(z, y) = exp(-|y| / 2) / 2` from the telegraph-equation
example. -/
noncomputable def telegraphExampleC0 : ℤˣ → C₀(ℝ, ℂ) := fun _ ↦
  { toFun := fun y : ℝ ↦ ((Real.exp (-|y| / 2) / 2 : ℝ) : ℂ)
    continuous_toFun := by fun_prop
    zero_at_infty' := by
      have h1 : Tendsto (fun y : ℝ ↦ |y|) (cocompact ℝ) atTop := by
        convert tendsto_norm_cocompact_atTop (E := ℝ) using 1
      have hnorm : Tendsto (fun y : ℝ ↦ -|y| / 2) (cocompact ℝ) atBot :=
        (tendsto_neg_atTop_atBot.comp h1).atBot_div_const (by norm_num)
      have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-|y| / 2) / 2) (cocompact ℝ) (𝓝 0) := by
        simpa only [Function.comp_def, zero_div] using
          (Real.tendsto_exp_atBot.comp hnorm).div_const 2
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hexp }

@[simp]
theorem telegraphExampleC0_apply (z : ℤˣ) (y : ℝ) :
    telegraphExampleC0 z y = ((Real.exp (-|y| / 2) / 2 : ℝ) : ℂ) := by rfl

/-- For every `0 < ε`, the rescaled lattice sampling of `telegraphExampleC0` belongs to
`ℓ²(ℤ × ℤˣ, ℂ)`. -/
theorem memℓp_rescaledInitFun_telegraphExampleC0 {ε : ℝ} (hε : 0 < ε) :
    Memℓp (rescaledInitFun telegraphExampleC0 ε) 2 := by
  refine memℓp_rescaledInitFun_of_le_one_add_abs (C := 1) zero_le_one (fun z y ↦ ?_) hε
  rw [telegraphExampleC0_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp_ge : 1 + |y| / 2 ≤ Real.exp (|y| / 2) := by linarith [Real.add_one_le_exp (|y| / 2)]
  rw [show Real.exp (-|y| / 2) = (Real.exp (|y| / 2))⁻¹ by rw [neg_div, Real.exp_neg],
    inv_eq_one_div, div_div]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

/-- Concrete `C₀(ℝ, ℂ)` profile `f(z, y) = (√(1 + |y|))⁻¹` decaying too slowly at infinity for
square-summability on `ℤ`. -/
noncomputable def slowDecayC0 : ℤˣ → C₀(ℝ, ℂ) := fun _ ↦
  { toFun := fun y : ℝ ↦ (((Real.sqrt (1 + |y|))⁻¹ : ℝ) : ℂ)
    continuous_toFun := Complex.continuous_ofReal.comp <| Continuous.inv₀ (by fun_prop) fun y ↦
      Real.sqrt_ne_zero'.mpr (by positivity)
    zero_at_infty' := by
      have h0 : Tendsto (fun y : ℝ ↦ |y|) (cocompact ℝ) atTop := by
        convert tendsto_norm_cocompact_atTop (E := ℝ) using 1
      have hsqrt : Tendsto (fun y : ℝ ↦ (Real.sqrt (1 + |y|))⁻¹) (cocompact ℝ) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop h0))
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hsqrt }

@[simp]
theorem slowDecayC0_apply (z : ℤˣ) (y : ℝ) :
    slowDecayC0 z y = (((Real.sqrt (1 + |y|))⁻¹ : ℝ) : ℂ) := by rfl

/-- Continuity and vanishing at infinity alone do not imply `ℓ²(ℤ × ℤˣ)` membership of the sampled
profile: `rescaledInitFun slowDecayC0 1` is not in `ℓ²`. -/
theorem not_memℓp_rescaledInitFun_slowDecayC0 :
    ¬ Memℓp (rescaledInitFun slowDecayC0 1) 2 := by
  intro hmem
  have hsum : Summable fun p : ℤ × ℤˣ ↦ ‖rescaledInitFun slowDecayC0 1 p‖ ^ 2 := by
    simpa using hmem.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℤ), (1 : ℤˣ))) :=
    fun _ _ h ↦ Int.ofNat.inj (Prod.mk.inj h).1
  have hnat := hsum.comp_injective hinj
  have heq : ((fun p ↦ ‖rescaledInitFun slowDecayC0 1 p‖ ^ 2) ∘
      fun n : ℕ ↦ ((n : ℤ), (1 : ℤˣ))) = fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    ext n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos1 : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
    simp only [Function.comp_apply, rescaledInitFun_def, one_mul, Int.cast_natCast,
      slowDecayC0_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos1)), inv_pow, Real.sq_sqrt hpos1.le,
      abs_of_nonneg hn0]
    push_cast; ring
  rw [heq] at hnat
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ)⁻¹) 1).mp hnat)

/-! ### Continuous-time Feynman expectation, spatial decay, and Markov shift -/

/-- Continuous-time Feynman expectation `ψ(t, y, z) = e^{t λ} 𝔼[i^{N_t} f(Y_t, Z_t)]` for initial
profile `f : ℤˣ → C₀(ℝ, ℂ)` and rate `lam`. -/
noncomputable def quantumScalingSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) : ℂ :=
  Complex.exp ((t : ℂ) * (lam : ℂ)) *
    ∫ ω, Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P

theorem quantumScalingSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    quantumScalingSol P N lam f t y z =
      Complex.exp ((t : ℂ) * (lam : ℂ)) *
        ∫ ω, Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P := by
  rfl

private noncomputable def c0SupBound (f : ℤˣ → C₀(ℝ, ℂ)) : ℝ := max ‖f 1‖ ‖f (-1)‖

private lemma norm_c0_apply_le (f : ℤˣ → C₀(ℝ, ℂ)) (w : ℤˣ) (u : ℝ) :
    ‖f w u‖ ≤ c0SupBound f := by
  rcases unitsInt_cases w with rfl | rfl
  · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f 1) u).trans (le_max_left _ _)
  · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f (-1)) u).trans (le_max_right _ _)

private lemma continuous_feynmanEval (f : ℤˣ → C₀(ℝ, ℂ)) (z : ℤˣ) :
    Continuous (fun p : ℕ × ℝ ↦ Complex.I ^ p.1 * f ((-1 : ℤˣ) ^ p.1 * z) p.2) := by
  rw [continuous_prod_of_discrete_left]; intro k; dsimp only; fun_prop

/-- Bochner integrability of the continuous-time Feynman integrand for any `IsCadlagPoissonProcess`.
-/
theorem integrable_quantumScalingIntegrand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    Integrable
      (fun ω ↦ Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω)) P := by
  have _ := hN.isProbabilityMeasure
  have hm : Measurable (fun ω ↦
      Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω)) := by
    have hpos_m : Measurable (telegraphPos N y z t) := by
      rw [show telegraphPos N y z t = fun ω ↦ y - ((z : ℤ) : ℝ) * telegraphProcess N t ω from
        funext (telegraphPos_def N y z t)]
      exact measurable_const.sub (measurable_const.mul (measurable_telegraphProcess hN t))
    have hpair : Measurable (fun ω ↦ (N t ω, telegraphPos N y z t ω)) :=
      (hN.measurable_eval t).prodMk hpos_m
    simpa only [Function.comp_def, maDirContinuous_def] using
      (continuous_feynmanEval f z).measurable.comp hpair
  refine Integrable.of_bound hm.aestronglyMeasurable (c0SupBound f)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact norm_c0_apply_le f _ _

/-- Initial value `ψ(0, y, z) = f z y` for any probability space with `N 0 = 0`. -/
@[simp]
theorem quantumScalingSol_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} (h0 : ∀ ω, N 0 ω = 0)
    (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (y : ℝ) (z : ℤˣ) :
    quantumScalingSol P N lam f 0 y z = f z y := by
  simp [quantumScalingSol_def, h0, maDirContinuous_def]

/-- `quantumScalingSol` depends only on the rate `lam` and initial profile `f`, and is invariant
across all `IsCadlagPoissonProcess` realizations. -/
theorem quantumScalingSol_eq_of_isCadlagPoissonProcess {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {N₂ : ℝ≥0 → Ω₂ → ℕ} {lam : ℝ≥0}
    (h₁ : IsCadlagPoissonProcess P₁ N₁ lam) (h₂ : IsCadlagPoissonProcess P₂ N₂ lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    quantumScalingSol P₁ N₁ lam f t y z = quantumScalingSol P₂ N₂ lam f t y z := by
  have _ := h₁.isProbabilityMeasure; have _ := h₂.isProbabilityMeasure
  simp only [quantumScalingSol_def]; congr 1
  let Φ : (ℝ≥0 → ℕ) → ℂ := fun p ↦
    Complex.I ^ (p t) * f ((-1 : ℤˣ) ^ (p t) * z) (y - ((z : ℤ) : ℝ) * pathTelegraph t p)
  have hΦ : Measurable Φ := by
    have hpair : Measurable (fun p : ℝ≥0 → ℕ ↦ (p t, y - ((z : ℤ) : ℝ) * pathTelegraph t p)) :=
      (measurable_pi_apply t).prodMk
        (measurable_const.sub (measurable_const.mul (measurable_pathTelegraph t)))
    exact (continuous_feynmanEval f z).measurable.comp hpair
  have hid := (h₁.identDistrib_path h₂).comp hΦ
  have heq₁ : (Φ ∘ fun ω s ↦ N₁ s ω) =
      fun ω ↦ Complex.I ^ (N₁ t ω) * f (maDirContinuous N₁ z t ω) (telegraphPos N₁ y z t ω) :=
    funext fun ω ↦ by
      simp [Φ, maDirContinuous_def, telegraphPos_def, telegraphProcess_eq_pathTelegraph h₁ t ω]
  have heq₂ : (Φ ∘ fun ω s ↦ N₂ s ω) =
      fun ω ↦ Complex.I ^ (N₂ t ω) * f (maDirContinuous N₂ z t ω) (telegraphPos N₂ y z t ω) :=
    funext fun ω ↦ by
      simp [Φ, maDirContinuous_def, telegraphPos_def, telegraphProcess_eq_pathTelegraph h₂ t ω]
  simpa only [heq₁, heq₂] using hid.integral_eq

/-- Spatial decay at infinity: for every `t ≥ 0` and `z ∈ ℤˣ`,
`y ↦ quantumScalingSol P N lam f t y z` vanishes along `cocompact ℝ`. -/
theorem tendsto_quantumScalingSol_cocompact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (z : ℤˣ) :
    Tendsto (fun y : ℝ ↦ quantumScalingSol P N lam f t y z) (cocompact ℝ) (𝓝 0) := by
  have _ := hN.isProbabilityMeasure
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (2 * Real.exp ((t : ℝ) * (lam : ℝ)))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨K₁, hK₁, hsub₁⟩ := Filter.mem_cocompact.mp
    ((Metric.tendsto_nhds.mp (ZeroAtInftyContinuousMapClass.zero_at_infty (f 1))) δ hδ)
  obtain ⟨K₂, hK₂, hsub₂⟩ := Filter.mem_cocompact.mp
    ((Metric.tendsto_nhds.mp (ZeroAtInftyContinuousMapClass.zero_at_infty (f (-1)))) δ hδ)
  rw [Filter.Eventually, Filter.mem_cocompact]
  obtain ⟨R₁, hR₁⟩ := hK₁.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hK₂.isBounded.subset_closedBall 0
  let R : ℝ := max (max R₁ R₂) 0 + (t : ℝ) + 1
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun y hy ↦ ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy
  have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
  have hsmall : ∀ ω, ‖Complex.I ^ (N t ω) *
      f (maDirContinuous N z t ω) (telegraphPos N y z t ω)‖ ≤ δ := fun ω ↦ by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have htele := abs_telegraphProcess_le N t ω
    have hpos_gt : max R₁ R₂ < |telegraphPos N y z t ω| := by
      have htri : |y| - |((z : ℤ) : ℝ) * telegraphProcess N t ω| ≤
          |y - ((z : ℤ) : ℝ) * telegraphProcess N t ω| := abs_sub_abs_le_abs_sub _ _
      rw [abs_mul, hz_abs, one_mul] at htri
      rw [telegraphPos_def]
      linarith [le_max_left (max R₁ R₂) 0]
    have hnot₁ : telegraphPos N y z t ω ∉ K₁ := fun hm ↦ not_le_of_gt
      ((le_max_left R₁ R₂).trans_lt hpos_gt) (by simpa [Real.norm_eq_abs] using hR₁ hm)
    have hnot₂ : telegraphPos N y z t ω ∉ K₂ := fun hm ↦ not_le_of_gt
      ((le_max_right R₁ R₂).trans_lt hpos_gt) (by simpa [Real.norm_eq_abs] using hR₂ hm)
    rcases unitsInt_cases (maDirContinuous N z t ω) with hw | hw
    · rw [hw]; have hd : dist (f 1 (telegraphPos N y z t ω)) 0 < δ := hsub₁ hnot₁
      rw [dist_zero_right] at hd; exact hd.le
    · rw [hw]; have hd : dist (f (-1) (telegraphPos N y z t ω)) 0 < δ := hsub₂ hnot₂
      rw [dist_zero_right] at hd; exact hd.le
  change dist (quantumScalingSol P N lam f t y z) 0 < ε
  rw [dist_zero_right, quantumScalingSol_def, norm_mul]
  have hexp_norm : ‖Complex.exp ((t : ℂ) * (lam : ℂ))‖ = Real.exp ((t : ℝ) * (lam : ℝ)) := by
    rw [show ((t : ℂ) * (lam : ℂ)) = (((t : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
  have hint_le : ‖∫ ω, Complex.I ^ (N t ω) *
      f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P‖ ≤ δ :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hsmall)).trans (by simp)
  calc ‖Complex.exp ((t : ℂ) * (lam : ℂ))‖ *
        ‖∫ ω, Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P‖
    _ ≤ Real.exp ((t : ℝ) * (lam : ℝ)) * δ := by
      rw [hexp_norm]; exact mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = ε / 2 := by dsimp only [δ]; field_simp [(Real.exp_pos _).ne']
    _ < ε := half_lt_self hε

private lemma telegraphProcess_add_eq {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ ω, Monotone (fun t ↦ N t ω))
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (h t : ℝ≥0) (ω : Ω) :
    telegraphProcess N (h + t) ω =
      telegraphProcess N h ω +
        (-1 : ℝ) ^ (N h ω) * telegraphProcess (fun s ω' ↦ N (h + s) ω' - N h ω') t ω := by
  have hint1 := intervalIntegrable_neg_one_pow (hcad ω) 0 (h : ℝ)
  have hint2 := intervalIntegrable_neg_one_pow (hcad ω) (h : ℝ) ((h : ℝ) + (t : ℝ))
  rw [telegraphProcess_def, NNReal.coe_add,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ← telegraphProcess_def]
  congr 1
  have hsub := intervalIntegral.integral_comp_add_right
    (fun s : ℝ ↦ (-1 : ℝ) ^ (N s.toNNReal ω)) (h : ℝ) (a := 0) (b := (t : ℝ))
  simp only [zero_add, add_comm (t : ℝ) (h : ℝ)] at hsub
  rw [← hsub, telegraphProcess_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
  rw [uIoc_of_le (NNReal.coe_nonneg t)] at hu
  have hu_nn : (u + (h : ℝ)).toNNReal = h + u.toNNReal := NNReal.coe_injective <| by
    rw [Real.coe_toNNReal _ (by linarith [hu.1, NNReal.coe_nonneg h]), NNReal.coe_add,
      Real.coe_toNNReal _ hu.1.le, add_comm]
  have hle : N h ω ≤ N (h + u.toNNReal) ω := hmono ω le_self_add
  rw [hu_nn, ← Nat.add_sub_of_le hle, pow_add, Nat.add_sub_cancel_left]

private lemma isCadlag_shift_sub {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ ω, Monotone (fun t ↦ N t ω))
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ (N t ω : ℝ))) (h : ℝ≥0) (ω : Ω) :
    IsCadlag (fun s : ℝ≥0 ↦ ((N (h + s) ω - N h ω : ℕ) : ℝ)) := by
  have heq : (fun s : ℝ≥0 ↦ ((N (h + s) ω - N h ω : ℕ) : ℝ)) =
      fun s : ℝ≥0 ↦ (N (h + s) ω : ℝ) - (N h ω : ℝ) :=
    funext fun s ↦ Nat.cast_sub (hmono ω le_self_add)
  have hcomp : IsCadlag ((fun t : ℝ≥0 ↦ (N t ω : ℝ)) ∘ fun s : ℝ≥0 ↦ h + s) :=
    isCadlag_comp_continuous_strictMono (hcad ω) (continuous_const.add continuous_id)
      (fun _ _ hlt ↦ add_lt_add_right hlt h)
  simpa only [heq, Function.comp_def, Pi.sub_def] using
    hcomp.sub (IsCadlag.const (c := (N h ω : ℝ)))

private lemma isCadlag_min_right {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (h : ℝ≥0) :
    IsCadlag (fun s : ℝ≥0 ↦ f (min s h)) where
  isRightContinuous x := by
    rcases lt_or_ge x h with hxh | hxh
    · rw [ContinuousWithinAt, min_eq_left hxh.le]
      refine (hf.isRightContinuous x).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hxh] with s hs using by rw [min_eq_left hs.2.le]
    · rw [ContinuousWithinAt, min_eq_right hxh]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right (hxh.trans (mem_Ioi.mp hs).le)]
  tendsto_nhdsLT x := by
    rcases le_or_gt x h with hxh | hxh
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT x
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_left ((mem_Iio.mp hs).le.trans hxh)]
    · refine ⟨f h, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hxh] with s hs using by rw [min_eq_right hs.1.le]

/-- Markov shift identity: for any `IsCadlagPoissonProcess P N lam`,
`ψ(t + h, y, z) = e^{h λ} 𝔼[i^{N_h} ψ(t, Y_h, Z_h)]`. -/
theorem quantumScalingSol_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t h : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    quantumScalingSol P N lam f (t + h) y z =
      Complex.exp ((h : ℂ) * (lam : ℂ)) *
        ∫ ω, Complex.I ^ (N h ω) *
          quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω) ∂P := by
  have _ := hN.isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℕ := fun s ω ↦ N (h + s) ω - N h ω
  let hist : Ω → (Iic h → ℕ) := fun ω u ↦ N u.1 ω
  have hhist_m : Measurable hist := measurable_pi_iff.mpr fun u ↦ hN.measurable_eval u.1
  have hM_m : Measurable (fun ω s ↦ M s ω) :=
    measurable_pi_iff.mpr fun s ↦ (hN.measurable_eval (h + s)).sub (hN.measurable_eval h)
  let clampExt : (Iic h → ℕ) → (ℝ≥0 → ℕ) := fun g s ↦ g ⟨min s h, min_le_right s h⟩
  have hclamp_m : Measurable clampExt :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (⟨min s h, min_le_right s h⟩ : Iic h)
  let Φ_past : (Iic h → ℕ) → ℕ × ℝ := fun g ↦ (g ⟨h, le_rfl⟩, pathTelegraph h (clampExt g))
  have hΦ_past_m : Measurable Φ_past :=
    (measurable_pi_apply (⟨h, le_rfl⟩ : Iic h)).prodMk ((measurable_pathTelegraph h).comp hclamp_m)
  let past : Ω → ℕ × ℝ := Φ_past ∘ hist
  have hpast_eq : ∀ ω, past ω = (N h ω, telegraphProcess N h ω) := fun ω ↦ by
    refine Prod.ext rfl ?_
    change pathTelegraph h (fun s ↦ N (min s h) ω) = telegraphProcess N h ω
    rw [pathTelegraph_eq_integral (fun _ _ hsu ↦ hN.monotone ω (min_le_min_right h hsu))
      (isCadlag_min_right (hN.isCadlag ω) h) h, telegraphProcess_def]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg h)] at hs
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  let Φ_fut : (ℝ≥0 → ℕ) → ℕ × ℝ := fun p ↦ (p t, pathTelegraph t p)
  have hΦ_fut_m : Measurable Φ_fut := (measurable_pi_apply t).prodMk (measurable_pathTelegraph t)
  let fut : Ω → ℕ × ℝ := Φ_fut ∘ (fun ω s ↦ M s ω)
  have hfut_eq : ∀ ω, fut ω = (M t ω, telegraphProcess M t ω) := fun ω ↦ by
    refine Prod.ext rfl ?_
    change pathTelegraph t (fun s ↦ M s ω) = telegraphProcess M t ω
    rw [telegraphProcess_def]
    exact pathTelegraph_eq_integral (p := fun s ↦ M s ω)
      (fun _ _ hsu ↦ Nat.sub_le_sub_right (hN.monotone ω (add_le_add_right hsu h)) _)
      (isCadlag_shift_sub hN.monotone hN.isCadlag h ω) t
  let orig : Ω → ℕ × ℝ := Φ_fut ∘ (fun ω s ↦ N s ω)
  have horig_eq : ∀ ω, orig ω = (N t ω, telegraphProcess N t ω) := fun ω ↦
    Prod.ext rfl (telegraphProcess_eq_pathTelegraph hN t ω).symm
  have hind : IndepFun past fut P :=
    ((hN.hasIndepIncrements.indepFun_shift_nat hN.measurable_eval
      (Eventually.of_forall hN.zero_at_zero) (Eventually.of_forall hN.monotone) h).comp
      hΦ_fut_m hΦ_past_m).symm
  have hid_fut : IdentDistrib fut orig P P :=
    (hN.hasIndepIncrements.identDistrib_shift_of_hasLaw_poissonMeasure hN.measurable_eval
      (Eventually.of_forall hN.zero_at_zero) (Eventually.of_forall hN.monotone) lam h
      fun _ _ hsu ↦ hN.hasLaw_sub hsu).comp hΦ_fut_m
  have hpast_m : Measurable past := hΦ_past_m.comp hhist_m
  have hfut_m : Measurable fut := hΦ_fut_m.comp hM_m
  have horig_m : Measurable orig := hΦ_fut_m.comp (measurable_pi_iff.mpr hN.measurable_eval)
  let K : (ℕ × ℝ) × (ℕ × ℝ) → ℂ := fun q ↦
    Complex.I ^ q.1.1 * (Complex.I ^ q.2.1 *
      f ((-1 : ℤˣ) ^ q.2.1 * ((-1 : ℤˣ) ^ q.1.1 * z))
        ((y - ((z : ℤ) : ℝ) * q.1.2) - ((((-1 : ℤˣ) ^ q.1.1 * z : ℤˣ) : ℤ) : ℝ) * q.2.2))
  have hK_cont : Continuous K := by
    let G : ℕ × (ℕ × ℝ) → ℂ := fun p ↦
      Complex.I ^ p.1 * (Complex.I ^ p.2.1 * f ((-1 : ℤˣ) ^ p.2.1 * ((-1 : ℤˣ) ^ p.1 * z)) p.2.2)
    have hG : Continuous G := by
      rw [continuous_prod_of_discrete_left]; intro k₁
      exact (continuous_feynmanEval f ((-1 : ℤˣ) ^ k₁ * z)).const_smul (Complex.I ^ k₁)
    have hφ : Continuous (fun q : (ℕ × ℝ) × (ℕ × ℝ) ↦
        (q.1.1, (q.2.1,
          (y - ((z : ℤ) : ℝ) * q.1.2) - ((((-1 : ℤˣ) ^ q.1.1 * z : ℤˣ) : ℤ) : ℝ) * q.2.2))) := by
      refine continuous_fst.fst.prodMk (continuous_snd.fst.prodMk ?_)
      refine (continuous_const.sub (continuous_const.mul continuous_fst.snd)).sub
        (Continuous.mul ?_ continuous_snd.snd)
      exact (continuous_of_discreteTopology
        (f := fun k : ℕ ↦ ((((-1 : ℤˣ) ^ k * z : ℤˣ) : ℤ) : ℝ))).comp continuous_fst.fst
    exact hG.comp hφ
  have _ : IsProbabilityMeasure (P.map past) :=
    (Measure.isProbabilityMeasure_map_iff hpast_m.aemeasurable).mpr hN.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map fut) :=
    (Measure.isProbabilityMeasure_map_iff hfut_m.aemeasurable).mpr hN.isProbabilityMeasure
  have hK_int : Integrable K ((P.map past).prod (P.map fut)) :=
    Integrable.of_bound hK_cont.measurable.aestronglyMeasurable (c0SupBound f)
      (Eventually.of_forall fun q ↦ by
        simp only [K, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        exact norm_c0_apply_le f _ _)
  have hmap_prod : P.map (fun ω ↦ (past ω, fut ω)) = (P.map past).prod (P.map fut) :=
    (indepFun_iff_map_prod_eq_prod_map_map hpast_m.aemeasurable hfut_m.aemeasurable).mp hind
  have hpoint : ∀ ω,
      Complex.I ^ (N (t + h) ω) *
        f (maDirContinuous N z (t + h) ω) (telegraphPos N y z (t + h) ω) =
      K (past ω, fut ω) := fun ω ↦ by
    rw [add_comm t h, hpast_eq, hfut_eq]
    have hN_split : N (h + t) ω = N h ω + M t ω :=
      (Nat.add_sub_of_le (hN.monotone ω le_self_add)).symm
    have hdir : maDirContinuous N z (h + t) ω =
        (-1 : ℤˣ) ^ (M t ω) * ((-1 : ℤˣ) ^ (N h ω) * z) := by
      rw [maDirContinuous_def, hN_split, pow_add]; ac_rfl
    have hpos : telegraphPos N y z (h + t) ω =
        (y - ((z : ℤ) : ℝ) * telegraphProcess N h ω) -
          ((((-1 : ℤˣ) ^ (N h ω) * z : ℤˣ) : ℤ) : ℝ) * telegraphProcess M t ω := by
      rw [telegraphPos_def, telegraphProcess_add_eq hN.monotone hN.isCadlag h t ω,
        Units.val_mul, neg_one_pow_unitsInt]
      push_cast; ring
    dsimp only [K]; rw [hN_split, pow_add, hdir, hpos, mul_assoc]
  have hint_eq : ∫ ω, K (past ω, fut ω) ∂P =
      ∫ ω₁, Complex.I ^ (N h ω₁) *
        (∫ ω₂, Complex.I ^ (N t ω₂) *
          f (maDirContinuous N (maDirContinuous N z h ω₁) t ω₂)
            (telegraphPos N (telegraphPos N y z h ω₁) (maDirContinuous N z h ω₁) t ω₂) ∂P) ∂P := by
    have h1 : ∫ ω, K (past ω, fut ω) ∂P = ∫ q, K q ∂((P.map past).prod (P.map fut)) := by
      rw [← hmap_prod, integral_map (hpast_m.prodMk hfut_m).aemeasurable
        hK_cont.measurable.aestronglyMeasurable]
    rw [h1, integral_prod _ hK_int, hid_fut.map_eq]
    have h2 : ∀ p₁ : ℕ × ℝ,
        ∫ p₂, K (p₁, p₂) ∂(P.map orig) = ∫ ω₂, K (p₁, orig ω₂) ∂P := fun p₁ ↦
      integral_map horig_m.aemeasurable
        (hK_cont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    simp_rw [h2]
    have hmeas_inner : AEStronglyMeasurable (fun p₁ : ℕ × ℝ ↦ ∫ ω₂, K (p₁, orig ω₂) ∂P)
        (P.map past) := by
      rw [← funext h2, ← hid_fut.map_eq]
      exact hK_int.aestronglyMeasurable.integral_prod_right'
    rw [integral_map hpast_m.aemeasurable hmeas_inner]
    refine integral_congr_ae (Eventually.of_forall fun ω₁ ↦ ?_)
    simp_rw [hpast_eq, horig_eq, K, integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω₂ ↦ ?_)
    simp [maDirContinuous_def, telegraphPos_def]
  simp only [quantumScalingSol_def]
  rw [integral_congr_ae (Eventually.of_forall hpoint), hint_eq, NNReal.coe_add, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_comm (Complex.exp ((t : ℂ) * (lam : ℂ)))]
  simp_rw [← mul_assoc (Complex.I ^ _),
    mul_comm (Complex.I ^ _) (Complex.exp ((t : ℂ) * (lam : ℂ))), mul_assoc, integral_const_mul]

/-! ### Hyperbolic quantum scaling limit -/

private lemma ae_eventually_canPoissonCount_floor_eq {lam : ℝ≥0} (hlam : 0 < lam) (t : ℝ≥0) :
    ∀ᵐ ω ∂canPoissonMeasure lam, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      canPoissonCount (Real.toNNReal ((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε)) ω = canPoissonCount t ω := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · refine Eventually.of_forall fun ω ↦ ?_
    filter_upwards [self_mem_nhdsWithin] with ε _ using by simp
  · have hno_hit : ∀ n : ℕ, n ≠ 0 →
        canPoissonMeasure lam {ω | arrival canInterarrival n ω = t} = 0 := fun n hn ↦ by
      have hlaw := hasLaw_arrival_gammaMeasure (iIndepFun_canInterarrival hlam)
        (hasLaw_canInterarrival hlam) hn
      have heq_set : {ω | arrival canInterarrival n ω = t} =
          (fun ω ↦ (arrival canInterarrival n ω : ℝ)) ⁻¹' {(t : ℝ)} := by
        ext ω; simp [← NNReal.coe_inj]
      rw [heq_set,
        ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
        hlaw.map_eq, gammaMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, lintegral_zero_measure]
    have hae_ne : ∀ᵐ ω ∂canPoissonMeasure lam, ∀ m : ℕ,
        arrival canInterarrival (m + 1) ω ≠ t :=
      ae_all_iff.mpr fun m ↦ ae_iff.mpr (by simpa using hno_hit (m + 1) (Nat.succ_ne_zero m))
    filter_upwards [ae_tendsto_arrival_canInterarrival hlam, hae_ne] with ω hω hne
    let k : ℕ := canPoissonCount t ω
    have hk_iff : arrival canInterarrival k ω ≤ t ∧ t < arrival canInterarrival (k + 1) ω := by
      have hc : renewalCountNat canInterarrival t ω = k := by rw [← canPoissonCount_def]
      exact (renewalCountNat_eq_iff hω).mp hc
    have hk_lt : arrival canInterarrival k ω < t := by
      rcases k with _ | m
      · simpa using ht_pos
      · exact lt_of_le_of_ne hk_iff.1 (hne m)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (NNReal.coe_lt_coe.mpr hk_lt))] with
      ε ⟨hε_pos, hε_lt⟩
    let u : ℝ≥0 := Real.toNNReal ((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε)
    have hu_coe : (u : ℝ) = (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε := Real.coe_toNNReal _ (by positivity)
    have hu_le : u ≤ t := by
      rw [← NNReal.coe_le_coe, hu_coe]
      exact (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
    have hu_gt : arrival canInterarrival k ω < u := by
      rw [← NNReal.coe_lt_coe, hu_coe]
      have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) / ε)) hε_pos
      rw [add_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hmul; linarith
    change canPoissonCount u ω = k
    rw [canPoissonCount_def]
    exact (renewalCountNat_eq_iff hω).mpr ⟨hu_gt.le, hu_le.trans_lt hk_iff.2⟩

/-- Hyperbolic quantum scaling limit: for any `0 < lam`, `f : ℤˣ → C₀(ℝ, ℂ)` with `ℓ²` lattice
samplings `hℓ2`, and `IsCadlagPoissonProcess P N lam`, the rescaled homogeneous rotation quantum
walk converges pointwise to `quantumScalingSol P N lam f t y z` as `ε → 0⁺`. -/
theorem tendsto_quantum_scaling_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hlam : 0 < lam) (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (hℓ2 : ∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2)
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        rotQuantumWalk (ε * (lam : ℝ)) (rescaledInitState f ε (hℓ2 ε hε)) ⌊(t : ℝ) / ε⌋₊
          (⌊y / ε⌋, z) else 0)
      (𝓝[>] 0) (𝓝 (quantumScalingSol P N lam f t y z)) := by
  have _ := isProbabilityMeasure_canPoissonMeasure hlam
  have hcan := isCadlagPoissonProcess_canPoissonCount hlam
  rw [quantumScalingSol_eq_of_isCadlagPoissonProcess hN hcan]
  let discInc : ℝ → ℕ → (ℕ → ℝ≥0) → ℕ := fun ε j ω ↦
    canPoissonCount (Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε)) ω -
      canPoissonCount (Real.toNNReal ((j : ℝ) * ε)) ω
  have hdisc_sum : ∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ) (ω : ℕ → ℝ≥0),
      ∑ j ∈ Finset.range n, discInc ε j ω =
        canPoissonCount (Real.toNNReal ((n : ℝ) * ε)) ω := fun {ε} hε n ω ↦ by
    induction n with
    | zero => simp [hcan.zero_at_zero ω]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact Nat.add_sub_of_le (hcan.monotone ω (Real.toNNReal_mono (by push_cast; linarith)))
  let F_int : ℝ → (ℕ → ℝ≥0) → ℂ := fun ε ω ↦ if 0 < ε then
    Complex.I ^ (maState (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω).val *
      f ((-1 : ℤˣ) ^ (maState (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω).val * z)
        (ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω : ℤ) : ℝ)) else 0
  have hF_rep : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (if hε : 0 < ε then rotQuantumWalk (ε * (lam : ℝ)) (rescaledInitState f ε (hℓ2 ε hε))
          ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0) =
        Complex.exp ((⌊(t : ℝ) / ε⌋₊ : ℂ) * (ε * (lam : ℝ) : ℝ)) *
          ∫ ω, F_int ε ω ∂canPoissonMeasure lam := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    replace hε : 0 < ε := hε
    simp only [hε, ↓reduceDIte]
    have hθ_coe : ((Real.toNNReal (ε * (lam : ℝ)) : ℝ≥0) : ℝ) = ε * (lam : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    have hind : iIndepFun (discInc ε) (canPoissonMeasure lam) :=
      hcan.hasIndepIncrements.nat fun _ _ hij ↦
        Real.toNNReal_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hε.le)
    have hlaw : ∀ j, HasLaw (discInc ε j)
        (poissonMeasure (Real.toNNReal (ε * (lam : ℝ)))) (canPoissonMeasure lam) := fun j ↦ by
      have hle : Real.toNNReal ((j : ℝ) * ε) ≤ Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε) :=
        Real.toNNReal_mono (by push_cast; linarith)
      have hrate : lam * (Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε) - Real.toNNReal ((j : ℝ) * ε)) =
          Real.toNNReal (ε * (lam : ℝ)) := NNReal.coe_injective <| by
        rw [NNReal.coe_mul, NNReal.coe_sub hle, Real.coe_toNNReal _ (by positivity),
          Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
        push_cast; ring
      simpa only [hrate] using hcan.hasLaw_sub hle
    rw [← hθ_coe, feynman_formula_maAdditive (Real.toNNReal (ε * (lam : ℝ))) (discInc ε)
      hind hlaw (rescaledInitState f ε (hℓ2 ε hε)) ⌊(t : ℝ) / ε⌋₊ ⌊y / ε⌋ z, hθ_coe]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [F_int, hε, rescaledInitState_apply]
  refine Tendsto.congr' (EventuallyEq.symm hF_rep) ?_
  rw [quantumScalingSol_def]
  refine Tendsto.mul ?_ ?_
  · have hfl_lim : Tendsto (fun ε : ℝ ↦ (⌊(t : ℝ) / ε⌋₊ : ℝ) * (ε * (lam : ℝ))) (𝓝[>] 0)
        (𝓝 ((t : ℝ) * (lam : ℝ))) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (NNReal.coe_pos.mpr hlam))] with ε ⟨hε_pos, hε_lt⟩
      have hle : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) :=
        (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
      have hlt : (t : ℝ) - ε < (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε := by
        have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) / ε)) hε_pos
        rw [add_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hm; linarith
      rw [Real.dist_eq, show (⌊(t : ℝ) / ε⌋₊ : ℝ) * (ε * (lam : ℝ)) - (t : ℝ) * (lam : ℝ) =
        ((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε - (t : ℝ)) * (lam : ℝ) by ring, abs_mul,
        abs_of_nonpos (sub_nonpos.mpr hle), abs_of_pos (NNReal.coe_pos.mpr hlam)]
      have hsub_lt : -((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε - (t : ℝ)) < ε := by linarith
      exact (mul_lt_mul_of_pos_right hsub_lt (NNReal.coe_pos.mpr hlam)).trans
        ((lt_div_iff₀ (NNReal.coe_pos.mpr hlam)).mp hε_lt)
    have hc : Tendsto (fun ε : ℝ ↦ (((⌊(t : ℝ) / ε⌋₊ : ℝ) * (ε * (lam : ℝ)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((t : ℝ) * (lam : ℝ) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hfl_lim
    have heq_exp : (fun ε : ℝ ↦ Complex.exp ((⌊(t : ℝ) / ε⌋₊ : ℂ) * (ε * (lam : ℝ) : ℝ))) =
        fun ε : ℝ ↦ Complex.exp (((⌊(t : ℝ) / ε⌋₊ : ℝ) * (ε * (lam : ℝ)) : ℝ) : ℂ) := by
      ext ε; push_cast; rfl
    rw [heq_exp, show ((t : ℂ) * (lam : ℂ)) = (((t : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    exact (Complex.continuous_exp.tendsto _).comp hc
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ c0SupBound f) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      have hm_disc : ∀ j, Measurable (discInc ε j) :=
        fun j ↦ (hcan.measurable_eval _).sub (hcan.measurable_eval _)
      have hm_sum : Measurable (fun ω ↦ ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, discInc ε j ω) :=
        Finset.measurable_sum _ fun j _ ↦ hm_disc j
      have hm_pos : Measurable (fun ω ↦
          ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω : ℤ) : ℝ)) := by
        simp only [maAdditive_def]
        refine measurable_const.mul
          ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_const.sub
            (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))))
        simp only [maState_def]
        exact (Measurable.of_discrete (f := fun k : ℕ ↦ (-1 : ℤ) ^ ((k : ZMod 4).val))).comp
          (Finset.measurable_sum _ fun i _ ↦ hm_disc i)
      have heq_F : F_int ε = fun ω ↦
          (fun p : ℕ × ℝ ↦ Complex.I ^ p.1 * f ((-1 : ℤˣ) ^ p.1 * z) p.2)
            (∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, discInc ε j ω,
              ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω : ℤ) : ℝ)) := by
        ext ω
        simp only [F_int, hε, ↓reduceIte, complex_I_pow_maState, ← maDir_def,
          maDir_eq_neg_one_pow_sum]
      rw [heq_F]
      exact
        ((continuous_feynmanEval f z).measurable.comp (hm_sum.prodMk hm_pos)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      refine Eventually.of_forall fun ω ↦ ?_
      simp only [F_int, hε, ↓reduceIte, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact norm_c0_apply_le f _ _
    · filter_upwards [ae_eventually_canPoissonCount_floor_eq hlam t] with ω hω_eq
      have hpos_lim : Tendsto (fun ε : ℝ ↦ rescaledPosPath (discInc ε) y z ε ω t) (𝓝[>] 0)
          (𝓝 (telegraphPos canPoissonCount y z t ω)) := by
        refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
        let C : ℝ := 2 * (canPoissonCount t ω : ℝ) + 2
        have hC_pos : 0 < C := by dsimp only [C]; positivity
        filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hC_pos)] with ε ⟨hε_pos, hε_lt⟩
        simp only [rescaledPosPath_apply_of_pos _ _ _ hε_pos, maPos_eq_sub_mul_maAdditive,
          telegraphPos_def, Real.dist_eq]
        let n : ℕ := ⌊(t : ℝ) / ε⌋₊
        have hn_le : (n : ℝ) * ε ≤ (t : ℝ) :=
          (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
        have ht_lt : (t : ℝ) < ((n + 1 : ℕ) : ℝ) * ε := by
          have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) / ε)) hε_pos
          rw [div_mul_cancel₀ _ hε_pos.ne'] at hm; exact_mod_cast hm
        have hsum_add : (maAdditive (discInc ε) n ω : ℝ) =
            ∑ j ∈ Finset.range n,
              (-1 : ℝ) ^ (canPoissonCount (Real.toNNReal ((j : ℝ) * ε)) ω) := by
          simp only [maAdditive_def, Int.cast_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hm : (-1 : ℤ) ^ (maState (discInc ε) j ω).val =
              (-1 : ℤ) ^ (∑ i ∈ Finset.range j, discInc ε i ω) := by
            have h := congr_arg Units.val
              (neg_one_unitsInt_pow_zmod4 (∑ i ∈ Finset.range j, discInc ε i ω))
            simpa only [maState_def, neg_one_pow_unitsInt] using h
          rw [hm, hdisc_sum hε_pos]; push_cast; rfl
        have hint_step := abs_sum_mul_sub_integral_neg_one_pow_le (hcan.monotone ω)
          (hcan.isCadlag ω) hε_pos n
        have hint1 := intervalIntegrable_neg_one_pow (hcan.isCadlag ω) 0 ((n : ℝ) * ε)
        have hint2 := intervalIntegrable_neg_one_pow (hcan.isCadlag ω) ((n : ℝ) * ε) (t : ℝ)
        let e₁ : ℝ := ε * (⌊y / ε⌋ : ℝ) - y
        let e₂ : ℝ := ε * (maAdditive (discInc ε) n ω : ℝ) -
          ∫ s in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)
        let e₃ : ℝ := ∫ s in ((n : ℝ) * ε)..(t : ℝ), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)
        have he₃ : |e₃| ≤ ε := by
          dsimp only [e₃]; rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
            fun _ _ ↦ by simp).trans ?_
          rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hn_le)]; push_cast at ht_lt; linarith
        have he₁ : |e₁| < ε := by
          have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y / ε)) hε_pos.le
          have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / ε)) hε_pos
          rw [mul_div_cancel₀ _ hε_pos.ne'] at hm1 hm2
          dsimp only [e₁]; rw [abs_of_nonpos (by linarith)]; linarith
        have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
        have htele_split := (telegraphProcess_def canPoissonCount t ω).trans
          (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
        have hcount_le : ((canPoissonCount (Real.toNNReal ((n : ℝ) * ε)) ω -
            canPoissonCount 0 ω : ℕ) : ℝ) ≤ (canPoissonCount t ω : ℝ) := by
          exact_mod_cast (Nat.sub_le _ _).trans
            (hcan.monotone ω (Real.toNNReal_le_iff_le_coe.mpr hn_le))
        have he₂ : |e₂| ≤ 2 * ε * (canPoissonCount t ω : ℝ) := by
          dsimp only [e₂]; rw [hsum_add]; exact hint_step.trans (by gcongr)
        change |ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) n ω : ℤ) : ℝ) -
          (y - ((z : ℤ) : ℝ) * telegraphProcess canPoissonCount t ω)| < δ
        rw [show ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) n ω : ℤ) : ℝ) -
            (y - ((z : ℤ) : ℝ) * telegraphProcess canPoissonCount t ω) =
            e₁ - ((z : ℤ) : ℝ) * (e₂ - e₃) by
          dsimp only [e₁, e₂, e₃]; rw [htele_split]; push_cast; ring]
        calc |e₁ - ((z : ℤ) : ℝ) * (e₂ - e₃)|
          _ ≤ |e₁| + |((z : ℤ) : ℝ)| * (|e₂| + |e₃|) := by
            refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
          _ < ε + 1 * (2 * ε * (canPoissonCount t ω : ℝ) + ε) := by rw [hz_abs]; linarith
          _ = C * ε := by dsimp only [C]; ring
          _ < δ := by rwa [mul_comm, ← lt_div_iff₀ hC_pos]
      have hcont := ((map_continuous (f (maDirContinuous canPoissonCount z t ω))).tendsto _).comp
        hpos_lim
      have hmul_lim := tendsto_const_nhds (x := Complex.I ^ (canPoissonCount t ω)).mul hcont
      refine hmul_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hω_eq] with ε hε heq_cnt
      replace hε : 0 < ε := hε
      simp only [Function.comp_def, F_int, hε, ↓reduceIte, rescaledPosPath_apply_of_pos _ _ _ hε,
        maPos_eq_sub_mul_maAdditive, complex_I_pow_maState, ← maDir_def, maDir_eq_neg_one_pow_sum,
        hdisc_sum hε, heq_cnt, maDirContinuous_def]

end Papers.arxiv_2510_12038
