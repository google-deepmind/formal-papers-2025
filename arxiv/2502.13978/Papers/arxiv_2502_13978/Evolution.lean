module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen Lobo, Saravanan Arumugam, "On the
   dynamical evolution of randomness Part A: Random experiments as dynamical systems",
   arXiv:2502.13978 (v2), https://arxiv.org/abs/2502.13978v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2502_13978.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-Trial Evolution Equations and LLN Convergence of Λ-Entropy

This module formalizes the differential, integral, and asymptotic Law of Large Numbers results
in Section 2 of Lobo and Arumugam (`arXiv:2502.13978v2`): the logarithmic derivative identity
for `Λ_σ`, the frequency-product evolution law in terms of `σ_ε`, the individual outcome and
pairwise frequency-difference ODEs (for general `m` and `m = 2`), the integral representation
for `fⱼ(n) - fⱼ(n₀)` on `[n₀, n]` (`n₀ > 0`), and almost-sure convergence `Λ_σ → Λ_σ^0` and
`σ_ε → 0` for i.i.d. random experiments.

## Main declarations

* `Papers.arxiv_2502_13978.hasDerivAt_lambdaEntropy`: derivative formula for `Λ_σ(t)`.
* `Papers.arxiv_2502_13978.hasDerivAt_log_lambdaEntropy`: logarithmic derivative of `Λ_σ(t)`.
* `Papers.arxiv_2502_13978.hasDerivAt_prod_freq_eq_chance`: frequency-product law via `σ_ε`.
* `Papers.arxiv_2502_13978.deriv_freq_eq`: individual outcome frequency ODE (`dfⱼ/dt`).
* `Papers.arxiv_2502_13978.deriv_freq_sub_eq`: pairwise difference ODE (`d(fⱼ - fₖ)/dt`).
* `Papers.arxiv_2502_13978.freq_sub_eq_integral`: integral representation on `[n₀, n]`.
* `Papers.arxiv_2502_13978.strong_law_lambdaEntropy_ae`: SLLN convergence `Λ_σ → Λ_σ^0` a.s.

## Source correspondence

* `hasDerivAt_lambdaEntropy`, `hasDerivAt_log_lambdaEntropy`: equation (11) (`main.tex:117`).
* `hasDerivAt_prod_freq_eq_chance`: equations (12)–(13) (`main.tex:125-134`).
* `deriv_freq_two_outcome`, `deriv_freq_sub_two_outcome`: equations (18)–(19)
  (`main.tex:145-146`).
* `deriv_freq_eq`: equation (20) (`main.tex:150`).
* `deriv_freq_sub_eq`: equation (21) (`main.tex:151`).
* `recover_log_deriv_from_deriv_freq`: `main.tex:153`.
* `freq_sub_eq_integral`: equation (22) (`main.tex:155, 157, 180`).
* `tendsto_lambdaEntropy_of_tendsto_empiricalProb`, `strong_law_lambdaEntropy_ae`:
  equations (6)–(7) (`main.tex:26, 86, 91`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13978

open Filter MeasureTheory ProbabilityTheory Topology

noncomputable section

/-- Product rule for strictly nonzero differentiable frequency functions (`main.tex:114`). -/
theorem hasDerivAt_prod_freq {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i : ι, HasDerivAt (f i) (f' i) t) (hpos : ∀ i : ι, f i t ≠ 0) :
    HasDerivAt (fun s ↦ ∏ i : ι, f i s)
      ((∏ i : ι, f i t) * ∑ i : ι, f' i / f i t) t := by
  classical
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ ↦ hf i)
  convert hprod using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j t) (Finset.mem_univ i)]
  have hi : f i t ≠ 0 := hpos i
  field_simp

/-- First-principle derivative of `Λ_σ(t) = (∏ᵢ fᵢ(t)) / t^m` (`main.tex:117`). -/
theorem hasDerivAt_lambdaEntropy {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i : ι, HasDerivAt (f i) (f' i) t) (hpos : ∀ i : ι, f i t ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun s ↦ lambdaEntropy (fun i ↦ f i s) s)
      (lambdaEntropy (fun i ↦ f i t) t *
        ((∑ i : ι, f' i / f i t) - (Fintype.card ι : ℝ) / t)) t := by
  have hfun : (fun s ↦ lambdaEntropy (fun i ↦ f i s) s) =
      fun s ↦ (∏ i : ι, f i s) * (s ^ Fintype.card ι)⁻¹ := by
    ext s
    rw [lambdaEntropy_eq_prod_div_pow, div_eq_mul_inv]
  rw [hfun]
  have hp := hasDerivAt_prod_freq hf hpos
  have hpow : HasDerivAt (fun s : ℝ ↦ (s ^ Fintype.card ι)⁻¹)
      (-((Fintype.card ι : ℝ) * t ^ (Fintype.card ι - 1)) / (t ^ Fintype.card ι) ^ 2) t :=
    (hasDerivAt_pow (Fintype.card ι) t).inv (pow_ne_zero (Fintype.card ι) ht)
  have hmul := hp.mul hpow
  convert hmul using 1
  rw [lambdaEntropy_eq_prod_div_pow]
  cases hm : Fintype.card ι with
  | zero =>
      simp
  | succ k =>
      have htk : t ^ k ≠ 0 := pow_ne_zero k ht
      simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
      field_simp
      ring

/-- Logarithmic derivative of `Λ_σ(t)` when `fᵢ(t) > 0` and `t > 0` (`main.tex:117, 124`). -/
theorem hasDerivAt_log_lambdaEntropy {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i : ι, HasDerivAt (f i) (f' i) t) (hpos : ∀ i : ι, 0 < f i t) (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s))
      ((∑ i : ι, f' i / f i t) - (Fintype.card ι : ℝ) / t) t := by
  have hlam_pos : 0 < lambdaEntropy (fun i ↦ f i t) t :=
    (lambdaEntropy_nonneg (fun i ↦ (hpos i).le) ht.le).lt_of_ne' <| by
      rw [lambdaEntropy_eq_prod_div_pow]
      exact div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne')
        (pow_ne_zero _ ht.ne')
  have hlog := (hasDerivAt_lambdaEntropy hf (fun i ↦ (hpos i).ne') ht.ne').log hlam_pos.ne'
  convert hlog using 1
  field_simp [hlam_pos.ne']

/-- Identification of `deriv (fun s ↦ Real.log (Λ_σ(s))) t` with `malthusianGrowthRate f t`
(`main.tex:117, 271`). -/
theorem deriv_log_lambdaEntropy_eq {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) t) (hpos : ∀ i : ι, 0 < f i t) (ht : 0 < t) :
    deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t =
      malthusianGrowthRate f t := by
  rw [(hasDerivAt_log_lambdaEntropy (fun i ↦ (hf i).hasDerivAt) hpos ht).deriv,
    malthusianGrowthRate_def]

/-- Evolution of the frequency product `∏ᵢ fᵢ` expressed in terms of the empirical randomness
parameter `σ_ε` and sign `δ` (`main.tex:125-134`). -/
theorem hasDerivAt_prod_freq_eq_chance {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    (P : ι → ℝ) {t : ℝ} (hf : ∀ i : ι, HasDerivAt (f i) (f' i) t)
    (hpos : ∀ i : ι, 0 < f i t) (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∏ i : ι, f i s)
      ((∏ i : ι, f i t) *
        (deriv (fun s ↦ Real.log (theoreticalLambdaEntropy P +
          lambdaEntropySign (fun i ↦ f i s) P s *
            empiricalRandomnessParam (fun i ↦ f i s) P s)) t +
         (Fintype.card ι : ℝ) / t)) t := by
  have hfun : (fun s ↦ Real.log (theoreticalLambdaEntropy P +
      lambdaEntropySign (fun i ↦ f i s) P s *
        empiricalRandomnessParam (fun i ↦ f i s) P s)) =
      fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s) := by
    ext s
    rw [← lambdaEntropy_eq_theoretical_add_sign_mul]
  rw [hfun, (hasDerivAt_log_lambdaEntropy hf hpos ht).deriv]
  convert hasDerivAt_prod_freq hf (fun i ↦ (hpos i).ne') using 2
  ring

/-- General ODE for the growth rate `dfⱼ/dt` of an individual outcome frequency
(`main.tex:150`). -/
theorem deriv_freq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) t) (hpos : ∀ i : ι, 0 < f i t) (ht : 0 < t)
    (j : ι) :
    deriv (f j) t =
      f j t * deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t +
        empiricalProb (fun i ↦ f i t) t j * (Fintype.card ι : ℝ) -
        ∑ i ∈ Finset.univ.erase j,
          (empiricalProb (fun i ↦ f i t) t j / empiricalProb (fun i ↦ f i t) t i) *
            deriv (f i) t := by
  rw [deriv_log_lambdaEntropy_eq hf hpos ht, malthusianGrowthRate_def]
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ deriv (f i) t / f i t)
    (Finset.mem_univ j)
  rw [← hsplit]
  have hfj : f j t ≠ 0 := (hpos j).ne'
  have ht_ne : t ≠ 0 := ht.ne'
  have hsum_eq : ∑ i ∈ Finset.univ.erase j,
      (empiricalProb (fun i ↦ f i t) t j / empiricalProb (fun i ↦ f i t) t i) * deriv (f i) t =
      f j t * ∑ i ∈ Finset.univ.erase j, deriv (f i) t / f i t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi : f i t ≠ 0 := (hpos i).ne'
    simp only [empiricalProb_apply]
    field_simp
  rw [hsum_eq]
  simp only [empiricalProb_apply]
  field_simp
  ring

/-- Two-outcome (`m = 2`) specialization of the individual frequency ODE (`main.tex:145`). -/
theorem deriv_freq_two_outcome {f : Fin 2 → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 2, DifferentiableAt ℝ (f i) t) (hpos : ∀ i : Fin 2, 0 < f i t) (ht : 0 < t) :
    deriv (f 0) t =
      -(empiricalProb (fun i ↦ f i t) t 0 / empiricalProb (fun i ↦ f i t) t 1) * deriv (f 1) t +
        2 * empiricalProb (fun i ↦ f i t) t 0 +
        f 0 t * deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t := by
  have h := deriv_freq_eq hf hpos ht 0
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.sum_singleton, Fintype.card_fin] at h
  simp only [empiricalProb_apply] at h ⊢
  linarith

/-- General ODE for the pairwise frequency difference `d(fⱼ - fₖ)/dt` for `k ≠ j`
(`main.tex:151`). -/
theorem deriv_freq_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) t) (hpos : ∀ i : ι, 0 < f i t) (ht : 0 < t)
    (j k : ι) :
    deriv (fun s ↦ f j s - f k s) t =
      f j t * deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t +
        empiricalProb (fun i ↦ f i t) t j * (Fintype.card ι : ℝ) - deriv (f k) t -
        ∑ i ∈ Finset.univ.erase j,
          (empiricalProb (fun i ↦ f i t) t j / empiricalProb (fun i ↦ f i t) t i) *
            deriv (f i) t := by
  have hsub : deriv (fun s ↦ f j s - f k s) t = deriv (f j) t - deriv (f k) t :=
    deriv_sub (hf j) (hf k)
  rw [hsub, deriv_freq_eq hf hpos ht j]
  ring

/-- Two-outcome (`m = 2`) pairwise difference ODE `d(f₀ - f₁)/dt` (`main.tex:146`). -/
theorem deriv_freq_sub_two_outcome {f : Fin 2 → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 2, DifferentiableAt ℝ (f i) t) (hpos : ∀ i : Fin 2, 0 < f i t) (ht : 0 < t) :
    deriv (fun s ↦ f 0 s - f 1 s) t =
      2 * empiricalProb (fun i ↦ f i t) t 0 +
        f 0 t * deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t -
        deriv (f 1) t *
          (1 + empiricalProb (fun i ↦ f i t) t 0 / empiricalProb (fun i ↦ f i t) t 1) := by
  have hsub : deriv (fun s ↦ f 0 s - f 1 s) t = deriv (f 0) t - deriv (f 1) t :=
    deriv_sub (hf 0) (hf 1)
  rw [hsub, deriv_freq_two_outcome hf hpos ht]
  ring

/-- Recovering the logarithmic derivative of `Λ_σ` from the individual frequency ODE by
multiplying by `fⱼ(t)⁻¹` (`main.tex:153`). -/
theorem recover_log_deriv_from_deriv_freq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) t) (hpos : ∀ i : ι, 0 < f i t) (ht : 0 < t)
    (j : ι) :
    (f j t)⁻¹ *
      (deriv (f j) t - empiricalProb (fun i ↦ f i t) t j * (Fintype.card ι : ℝ) +
        ∑ i ∈ Finset.univ.erase j,
          (empiricalProb (fun i ↦ f i t) t j / empiricalProb (fun i ↦ f i t) t i) *
            deriv (f i) t) =
      deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t := by
  rw [deriv_freq_eq hf hpos ht j]
  have hfj : f j t ≠ 0 := (hpos j).ne'
  ring_nf
  field_simp

/-- Integral representation of `fⱼ(n) - fⱼ(n₀)` over `[n₀, n]` for `0 < n₀ ≤ n` when all
outcome frequencies are strictly positive and continuously differentiable on `[n₀, n]`
(`main.tex:155, 157, 180`). -/
theorem freq_sub_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → ℝ → ℝ} {n₀ n : ℝ}
    (hn₀ : 0 < n₀) (hle : n₀ ≤ n)
    (hpos : ∀ i : ι, ∀ t ∈ Set.Icc n₀ n, 0 < f i t)
    (hdiff : ∀ i : ι, ∀ t ∈ Set.Icc n₀ n, DifferentiableAt ℝ (f i) t)
    (hcont : ∀ i : ι, ContinuousOn (deriv (f i)) (Set.Icc n₀ n))
    (j : ι) :
    f j n - f j n₀ =
      ∫ t in n₀..n,
        (f j t * deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t +
          empiricalProb (fun i ↦ f i t) t j * (Fintype.card ι : ℝ) -
          ∑ i ∈ Finset.univ.erase j,
            (empiricalProb (fun i ↦ f i t) t j / empiricalProb (fun i ↦ f i t) t i) *
              deriv (f i) t) := by
  have hint_eq : Set.EqOn
      (fun t ↦ f j t * deriv (fun s ↦ Real.log (lambdaEntropy (fun i ↦ f i s) s)) t +
        empiricalProb (fun i ↦ f i t) t j * (Fintype.card ι : ℝ) -
        ∑ i ∈ Finset.univ.erase j,
          (empiricalProb (fun i ↦ f i t) t j / empiricalProb (fun i ↦ f i t) t i) *
            deriv (f i) t)
      (deriv (f j)) (Set.Icc n₀ n) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn₀ ht.1
    exact (deriv_freq_eq (fun i ↦ hdiff i t ht) (fun i ↦ hpos i t ht) ht_pos j).symm
  have huIcc : Set.uIcc n₀ n = Set.Icc n₀ n := Set.uIcc_of_le hle
  rw [intervalIntegral.integral_congr (huIcc ▸ hint_eq)]
  exact (intervalIntegral.integral_deriv_eq_sub
    (fun t ht ↦ hdiff j t (huIcc ▸ ht))
    ((hcont j).intervalIntegrable_of_Icc hle)).symm

private lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {L : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ s, g i n) atTop (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Deterministic LLN convergence of `Λ_σ`: if `Pᵢ^ε(n) → Pᵢ` as `n → ∞` for every outcome `i`,
then `Λ_σ(n) → Λ_σ^0` and `σ_ε(n) → 0` (`main.tex:86, 91`). -/
theorem tendsto_lambdaEntropy_of_tendsto_empiricalProb {ι : Type*} [Fintype ι]
    {f : ℕ → ι → ℝ} {P : ι → ℝ}
    (hlim : ∀ i : ι, Tendsto (fun n : ℕ ↦ empiricalProb (f n) n i) atTop (𝓝 (P i))) :
    Tendsto (fun n : ℕ ↦ lambdaEntropy (f n) n) atTop (𝓝 (theoreticalLambdaEntropy P)) := by
  simp only [lambdaEntropy_def, theoreticalLambdaEntropy_def]
  exact tendsto_finset_prod_real Finset.univ fun i _ ↦ hlim i

/-- Convergence of the empirical randomness parameter `σ_ε(n) → 0` when `Pᵢ^ε(n) → Pᵢ`
(`main.tex:91, 106`). -/
theorem tendsto_empiricalRandomnessParam_zero {ι : Type*} [Fintype ι]
    {f : ℕ → ι → ℝ} {P : ι → ℝ}
    (hlim : ∀ i : ι, Tendsto (fun n : ℕ ↦ empiricalProb (f n) n i) atTop (𝓝 (P i))) :
    Tendsto (fun n : ℕ ↦ empiricalRandomnessParam (f n) P n) atTop (𝓝 0) := by
  have h1 := (tendsto_lambdaEntropy_of_tendsto_empiricalProb hlim).sub_const
    (theoreticalLambdaEntropy P)
  rw [sub_self] at h1
  simpa only [empiricalRandomnessParam_def, abs_zero] using h1.abs

/-- Empirical count `fᵢ(n)(ω) = #{k < n | X k ω = i}` of outcome `i` in the first `n` trials of
a random sequence `X : ℕ → Ω → ι` (`main.tex:72`). -/
def outcomeCount {Ω ι : Type*} [DecidableEq ι] (X : ℕ → Ω → ι) (n : ℕ) (ω : Ω) (i : ι) : ℕ :=
  ((Finset.range n).filter (fun k ↦ X k ω = i)).card

/-- Strong Law of Large Numbers for `Λ`-entropy: for an i.i.d. sequence `X : ℕ → Ω → ι` of
measurable random outcomes on a probability space `(Ω, μ)`, almost surely `Λ_σ(n) → Λ_σ^0`
and `σ_ε(n) → 0` (`main.tex:26, 86, 91`). -/
theorem strong_law_lambdaEntropy_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ι} (hmeas : ∀ k : ℕ, Measurable (X k))
    (hindep : Pairwise (fun a b ↦ X a ⟂ᵢ[μ] X b))
    (hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ lambdaEntropy (fun i ↦ (outcomeCount X n ω i : ℝ)) n) atTop
        (𝓝 (theoreticalLambdaEntropy (fun i ↦ μ.real {ω | X 0 ω = i}))) ∧
      Tendsto (fun n : ℕ ↦
        empiricalRandomnessParam (fun i ↦ (outcomeCount X n ω i : ℝ))
          (fun i ↦ μ.real {ω | X 0 ω = i}) n) atTop (𝓝 0) := by
  have hae_each : ∀ i : ι, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ empiricalProb (fun j ↦ (outcomeCount X n ω j : ℝ)) n i) atTop
        (𝓝 (μ.real {ω | X 0 ω = i})) := by
    intro i
    let ind : ℕ → Ω → ℝ := fun k ω ↦ ({ω' | X k ω' = i}).indicator (fun _ ↦ (1 : ℝ)) ω
    have hset_meas : ∀ k : ℕ, MeasurableSet {ω' | X k ω' = i} :=
      fun k ↦ (hmeas k) (measurableSet_singleton i)
    have hint0 : Integrable (ind 0) μ :=
      (integrable_const (1 : ℝ)).indicator (hset_meas 0)
    have hindep_ind : Pairwise (fun a b ↦ ind a ⟂ᵢ[μ] ind b) := by
      intro a b hab
      have hcomp : (fun x : ι ↦ ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) x) ∘ X a = ind a ∧
          (fun x : ι ↦ ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) x) ∘ X b = ind b := by
        constructor <;> ext ω <;> simp [ind, Set.indicator]
      rw [← hcomp.1, ← hcomp.2]
      exact (hindep hab).comp
        (measurable_const.indicator (measurableSet_singleton i))
        (measurable_const.indicator (measurableSet_singleton i))
    have hident_ind : ∀ k : ℕ, IdentDistrib (ind k) (ind 0) μ μ := by
      intro k
      have hcomp : (fun x : ι ↦ ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) x) ∘ X k = ind k ∧
          (fun x : ι ↦ ({i} : Set ι).indicator (fun _ ↦ (1 : ℝ)) x) ∘ X 0 = ind 0 := by
        constructor <;> ext ω <;> simp [ind, Set.indicator]
      rw [← hcomp.1, ← hcomp.2]
      exact (hident k).comp (measurable_const.indicator (measurableSet_singleton i))
    have hslln := ProbabilityTheory.strong_law_ae_real ind hint0 hindep_ind hident_ind
    have hexp : μ[ind 0] = μ.real {ω | X 0 ω = i} := by
      simp [ind, integral_indicator_const (1 : ℝ) (hset_meas 0)]
    rw [hexp] at hslln
    filter_upwards [hslln] with ω hω
    have heq : (fun n : ℕ ↦ empiricalProb (fun j ↦ (outcomeCount X n ω j : ℝ)) n i) =
        (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ind k ω) / n) := by
      ext n
      rw [empiricalProb_apply]
      congr 1
      simp only [outcomeCount, ind, Finset.sum_boole, Set.indicator, Set.mem_ofPred_eq]
    rw [heq]
    exact hω
  rw [← ae_all_iff] at hae_each
  filter_upwards [hae_each] with ω hω
  exact ⟨tendsto_lambdaEntropy_of_tendsto_empiricalProb hω,
    tendsto_empiricalRandomnessParam_zero hω⟩

end

end Papers.arxiv_2502_13978
