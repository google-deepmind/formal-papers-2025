module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravabati Chingangbam, "On the statistical
   nature of Betti numbers and Euler characteristic of smooth random fields", arXiv:2507.06255,
   https://arxiv.org/abs/2507.06255v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_06255.MomentsAndVariance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Gaussian Euler-Characteristic Formula, Binomial Modeling, and Hypergeometric Limit

This module formalizes Sections 4B1, 4B3, and 4B4 of Pravabati Chingangbam, *On the statistical
nature of Betti numbers and
Euler characteristic of smooth random fields* (`arXiv:2507.06255v1`):

1. **Analytic Gaussian Euler characteristic expectation (Section 4B1, lines 500–504)**:
   `gaussianEulerMean2D r_c ν = A₂ ν exp(-ν² / 2)` with `A₂ = 1 / (4 √2 π^{3/2} r_c²)`,
   together with its odd reflection symmetry `⟨χ(-ν)⟩ = -⟨χ(ν)⟩`, vanishing at `ν = 0`, and
   sign agreement with `ν`.
2. **Binomial modeling of basis multiplicities (Section 4B3,
   lines 586–627)**: using Mathlib's
   `ProbabilityTheory.binomial` (`Bin(N, p)`), exact first and second moments `P[m_j] = p_j N` and
   `Var[m_j; P] = N p_j (1 - p_j)`, the resulting mean and variance of `b₀` under independent
   binomial multiplicities, the exact moments of `j * m_j`, and the mean and variance of `b₁` when
   `m̃_j` is modeled as `Bin(N, p̃_j)`.
3. **Semi-analytic Gaussian threshold inversion (Section 4B4,
   lines 651–681 and 719)**: exact inversion of `(⟨χ(ν)⟩, σ_χ²)`
   for `(N(ν), p₀(ν))` in the positive-threshold regime `ν > 0` and `(N(ν), p_{j_max}(ν))` in the
   negative-threshold regime `ν < 0`, as well as the non-existence of a Binomial fit at `ν = 0`
   where `⟨χ(0)⟩ = 0` and `σ_χ² > 0` (line 719).
4. **Hypergeometric-to-Binomial limit (line 727)**: convergence of the hypergeometric probability
   mass `C(K, k) C(M - K, N - k) / C(M, N)` to the binomial mass `C(N, k) p^k (1 - p)^{N - k}` as
   `M → ∞` with `K(M) / M → p`.

## Main declarations

* `Papers.arxiv_2507_06255.gaussianEulerAmp2D`,
  `Papers.arxiv_2507_06255.gaussianEulerMean2D`,
  `Papers.arxiv_2507_06255.gaussianEulerMean2D_neg`,
  `Papers.arxiv_2507_06255.gaussianEulerMean2D_zero`.
* `Papers.arxiv_2507_06255.variance_of_hasLaw_binomial`,
  `Papers.arxiv_2507_06255.integral_and_variance_randBetti0_2D_binomial`,
  `Papers.arxiv_2507_06255.integral_and_variance_mul_of_hasLaw_binomial`,
  `Papers.arxiv_2507_06255.integral_and_variance_sum_binomial`.
* `Papers.arxiv_2507_06255.binomial_pos_threshold_inversion`,
  `Papers.arxiv_2507_06255.binomial_neg_threshold_inversion`,
  `Papers.arxiv_2507_06255.no_binomial_fit_at_zero_mean`.
* `Papers.arxiv_2507_06255.hypergeomProb`,
  `Papers.arxiv_2507_06255.tendsto_hypergeomProb_binomial`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2507.06255v1`, Sections 4B1, 4B3,
and 4B4):

* Gaussian Euler characteristic (Section 4B1, lines 500–504): `gaussianEulerAmp2D`,
  `gaussianEulerMean2D`, `gaussianEulerMean2D_neg`, `gaussianEulerMean2D_zero`.
* Binomial model (Section 4B3, lines 586–627):
  `variance_of_hasLaw_binomial`, `integral_and_variance_randBetti0_2D_binomial`,
  `integral_and_variance_mul_of_hasLaw_binomial`, `integral_and_variance_sum_binomial`.
* Gaussian threshold inversion and `ν = 0` breakdown (Section 4B4, lines
  651–681, 719): `binomial_pos_threshold_inversion`, `binomial_neg_threshold_inversion`,
  `no_binomial_fit_at_zero_mean`.
* Hypergeometric limit (line 727): `hypergeomProb`, `tendsto_hypergeomProb_binomial`.

## Formalization Notes

In Section 4B3 (lines 612–615), the paper states that if `m_j` is Binomial-distributed
then `m̃_j ≡ j m_j` is also Binomial-distributed (and prints `^N C_j` instead of `^N C_k`); for
`j ≥ 2`, `j m_j` is supported on multiples of `j` and has variance `j² N p_j (1 - p_j)`. See
`Papers.arxiv_2507_06255.ErrataCounterexamples` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace Papers.arxiv_2507_06255

/-! ### Gaussian 2D Euler characteristic expectation formula -/

/-- Amplitude prefactor `A₂ = 1 / (4 √2 π^{3/2} r_c²)` in the Gaussian 2D Euler characteristic
formula (Section 4B1, line 503). -/
noncomputable def gaussianEulerAmp2D (r_c : ℝ) : ℝ :=
  1 / (4 * Real.sqrt 2 * Real.pi ^ ((3 : ℝ) / 2) * r_c ^ 2)

/-- Definitional unfolding of `gaussianEulerAmp2D`. -/
theorem gaussianEulerAmp2D_def (r_c : ℝ) :
    gaussianEulerAmp2D r_c = 1 / (4 * Real.sqrt 2 * Real.pi ^ ((3 : ℝ) / 2) * r_c ^ 2) := by
  rfl

/-- Analytic ensemble expectation per unit area `⟨χ(ν)⟩ = A₂ ν exp(-ν² / 2)` for a 2D Gaussian
random field (Section 4B1, line 500). -/
noncomputable def gaussianEulerMean2D (r_c ν : ℝ) : ℝ :=
  gaussianEulerAmp2D r_c * ν * Real.exp (- ν ^ 2 / 2)

/-- Definitional unfolding of `gaussianEulerMean2D`. -/
theorem gaussianEulerMean2D_def (r_c ν : ℝ) :
    gaussianEulerMean2D r_c ν = gaussianEulerAmp2D r_c * ν * Real.exp (- ν ^ 2 / 2) := by
  rfl

/-- Positivity of `A₂` for any nonzero coherence scale `r_c ≠ 0`. -/
theorem gaussianEulerAmp2D_pos {r_c : ℝ} (hr : r_c ≠ 0) : 0 < gaussianEulerAmp2D r_c := by
  unfold gaussianEulerAmp2D
  have hpi : 0 < Real.pi ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hr2 : 0 < r_c ^ 2 := sq_pos_of_ne_zero hr
  positivity

/-- Odd reflection symmetry `⟨χ(-ν)⟩ = -⟨χ(ν)⟩` of the Gaussian Euler characteristic mean. -/
theorem gaussianEulerMean2D_neg (r_c ν : ℝ) :
    gaussianEulerMean2D r_c (-ν) = - gaussianEulerMean2D r_c ν := by
  unfold gaussianEulerMean2D
  ring_nf

/-- Vanishing of `⟨χ(0)⟩ = 0` at threshold `ν = 0` (line 719). -/
@[simp]
theorem gaussianEulerMean2D_zero (r_c : ℝ) :
    gaussianEulerMean2D r_c 0 = 0 := by
  simp [gaussianEulerMean2D]

/-- For `r_c ≠ 0`, `⟨χ(ν)⟩ > 0` whenever `ν > 0`. -/
theorem gaussianEulerMean2D_pos_of_pos {r_c ν : ℝ} (hr : r_c ≠ 0) (hν : 0 < ν) :
    0 < gaussianEulerMean2D r_c ν := by
  unfold gaussianEulerMean2D
  have hA := gaussianEulerAmp2D_pos hr
  have hexp : 0 < Real.exp (- ν ^ 2 / 2) := Real.exp_pos _
  positivity

/-- For `r_c ≠ 0`, `⟨χ(ν)⟩ < 0` whenever `ν < 0`. -/
theorem gaussianEulerMean2D_neg_of_neg {r_c ν : ℝ} (hr : r_c ≠ 0) (hν : ν < 0) :
    gaussianEulerMean2D r_c ν < 0 := by
  have hpos := gaussianEulerMean2D_pos_of_pos hr (neg_pos.mpr hν)
  rw [gaussianEulerMean2D_neg] at hpos
  linarith

/-! ### Moments of Binomial random variables and Binomial topological sums -/

private lemma binomial_sum_mul_eq (n : ℕ) (p : I) :
    ∑ k ∈ Finset.Iic n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ) =
      (p : ℝ) * (n : ℝ) := by
  have h1 := integral_map_cast_binomial (R := ℝ) (n := n) (p := p) (fun x : ℝ ↦ x)
  have h2 := integral_of_hasLaw_binomial (X := id) (n := n) (p := p) (P := Bin(ℝ, n, p))
    ⟨aemeasurable_id, Measure.map_id⟩
  simpa [smul_eq_mul] using h1.symm.trans h2

private lemma binomial_sum_sq_eq (n : ℕ) (p : I) :
    ∑ k ∈ Finset.Iic n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ) ^ 2 =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + ((p : ℝ) * (n : ℝ)) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ((p : ℝ) * t + (1 - (p : ℝ))) ^ n
  let g : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.Iic n, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * t ^ k
  have hfg : f = g := by
    ext t
    dsimp [f, g]
    rw [add_pow, Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f ((n : ℝ) * (p : ℝ) * ((p : ℝ) * t + (1 - (p : ℝ))) ^ (n - 1)) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ (p : ℝ) * x + (1 - (p : ℝ))) (p : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (p : ℝ)).add_const (1 - (p : ℝ))
    refine ((hasDerivAt_pow n ((p : ℝ) * t + (1 - (p : ℝ)))).comp t hlin).congr_deriv ?_
    ring
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (∑ k ∈ Finset.Iic n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) * t ^ (k - 1))) t := by
    intro t
    have hterm : ∀ k ∈ Finset.Iic n,
        HasDerivAt
          (fun x : ℝ ↦ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * x ^ k)
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
            ((k : ℝ) * t ^ (k - 1))) t := by
      intro k _
      exact (hasDerivAt_pow k t).const_mul _
    have hsum := HasDerivAt.sum hterm
    have hfun : (∑ k ∈ Finset.Iic n,
        fun x : ℝ ↦ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * x ^ k) = g :=
      funext fun x ↦ Finset.sum_apply x (Finset.Iic n) _
    rwa [hfun] at hsum
  have hderiv_eq : ∀ t : ℝ,
      (∑ k ∈ Finset.Iic n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) * t ^ (k - 1))) =
      (n : ℝ) * (p : ℝ) * ((p : ℝ) * t + (1 - (p : ℝ))) ^ (n - 1) := by
    intro t
    have hg1 : HasDerivAt f
        (∑ k ∈ Finset.Iic n,
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
            ((k : ℝ) * t ^ (k - 1))) t :=
      hfg ▸ hg_deriv t
    exact hg1.unique (hf_deriv t)
  let f2 : ℝ → ℝ := fun t ↦ (n : ℝ) * (p : ℝ) * ((p : ℝ) * t + (1 - (p : ℝ))) ^ (n - 1)
  let g2 : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.Iic n,
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) * t ^ (k - 1))
  have hf2g2 : f2 = g2 := funext fun t ↦ (hderiv_eq t).symm
  have hf2_deriv : HasDerivAt f2
      ((n : ℝ) * (p : ℝ) *
        (((n - 1 : ℕ) : ℝ) * (p : ℝ) * ((p : ℝ) * 1 + (1 - (p : ℝ))) ^ (n - 2))) 1 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ (p : ℝ) * x + (1 - (p : ℝ))) (p : ℝ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (p : ℝ)).add_const (1 - (p : ℝ))
    refine (((hasDerivAt_pow (n - 1) ((p : ℝ) * 1 + (1 - (p : ℝ)))).comp 1 hlin).const_mul
      ((n : ℝ) * (p : ℝ))).congr_deriv ?_
    ring
  have hg2_deriv : HasDerivAt g2
      (∑ k ∈ Finset.Iic n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
          ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (k - 2)))) 1 := by
    have hterm : ∀ k ∈ Finset.Iic n,
        HasDerivAt
          (fun x : ℝ ↦
            (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) * x ^ (k - 1)))
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
            ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (k - 2)))) 1 := by
      intro k _
      exact ((hasDerivAt_pow (k - 1) (1 : ℝ)).const_mul (k : ℝ)).const_mul _
    have hsum := HasDerivAt.sum hterm
    have hfun : (∑ k ∈ Finset.Iic n,
        fun x : ℝ ↦
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) * x ^ (k - 1))) =
        g2 :=
      funext fun x ↦ Finset.sum_apply x (Finset.Iic n) _
    rwa [hfun] at hsum
  have h2_eq :
      (∑ k ∈ Finset.Iic n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
          ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) =
      (n : ℝ) * (p : ℝ) * (((n - 1 : ℕ) : ℝ) * (p : ℝ)) := by
    have hg2' : HasDerivAt f2
        (∑ k ∈ Finset.Iic n,
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) *
            ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (k - 2)))) 1 :=
      hf2g2 ▸ hg2_deriv
    have hu := hg2'.unique hf2_deriv
    simp only [one_pow, mul_one, add_sub_cancel] at hu
    exact hu
  have hterm_id : ∀ k ∈ Finset.Iic n,
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ) ^ 2 =
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) +
      (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k : ℝ) := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.cast_sub hk, Nat.cast_one]
      ring
  rw [Finset.sum_congr rfl hterm_id, Finset.sum_add_distrib, h2_eq, binomial_sum_mul_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.cast_sub hn, Nat.cast_one]
    ring

/-- **Variance of a Binomial random variable (Section 4B3, line 593)**: if `X` has law
`Bin(ℝ, N, p)` under `P`, then `Var[X; P] = N * p * (1 - p)` (and `X` is `L²`). -/
theorem variance_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {N : ℕ} {p : I}
    (hX : HasLaw X Bin(ℝ, N, p) P) :
    MemLp X 2 P ∧ Var[X; P] = (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hmem_id : MemLp (id : ℝ → ℝ) 2 Bin(ℝ, N, p) := by
    refine memLp_two_iff_integrable_sq aestronglyMeasurable_id |>.mpr ?_
    exact integrable_map_cast_binomial (fun x : ℝ ↦ x ^ 2)
  have hmem : MemLp X 2 P := by
    have hmap : MemLp (id : ℝ → ℝ) 2 (P.map X) := hX.map_eq.symm ▸ hmem_id
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable hX.aemeasurable).mp hmap
  have hvar : Var[X; P] = (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_eq_sub hmem_id]
    have hm1 : (Bin(ℝ, N, p))[id] = (p : ℝ) * (N : ℝ) := by
      simpa [smul_eq_mul] using
        (integral_map_cast_binomial (R := ℝ) (n := N) (p := p) (fun x : ℝ ↦ x)).trans
          (binomial_sum_mul_eq N p)
    have hm2 : (Bin(ℝ, N, p))[(id : ℝ → ℝ) ^ 2] =
        (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + ((p : ℝ) * (N : ℝ)) ^ 2 := by
      simpa [smul_eq_mul] using
        (integral_map_cast_binomial (R := ℝ) (n := N) (p := p) (fun x : ℝ ↦ x ^ 2)).trans
          (binomial_sum_sq_eq N p)
    rw [hm2, hm1]
    ring
  exact ⟨hmem, hvar⟩

/-- **Mean and variance of `b₀` under Binomial multiplicities (Section 4B3, lines
606–609)**: when `m_0, ..., m_{j_max}` are pairwise independent with
`m_j ~ Bin(N, p_j)`, `P[b₀] = ∑_j p_j N` and `Var[b₀; P] = ∑_j p_j (1 - p_j) N`. -/
theorem integral_and_variance_randBetti0_2D_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {j_max N : ℕ} {p : Fin (j_max + 1) → I}
    {m : Fin (j_max + 1) → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (m j) Bin(ℝ, N, p j) P)
    (hindep : Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k)) :
    P[randBettiZero2D m] = ∑ j : Fin (j_max + 1), (p j : ℝ) * (N : ℝ) ∧
    Var[randBettiZero2D m; P] =
      ∑ j : Fin (j_max + 1), (p j : ℝ) * (1 - (p j : ℝ)) * (N : ℝ) := by
  have hm : ∀ j, MemLp (m j) 2 P := fun j ↦ (variance_of_hasLaw_binomial (hlaw j)).1
  refine ⟨?_, ?_⟩
  · rw [integral_randBetti0_2D fun j ↦ (hm j).integrable (by norm_num)]
    refine Finset.sum_congr rfl fun j _ ↦ integral_of_hasLaw_binomial (hlaw j)
  · rw [variance_randBetti0_2D_of_pairwise_indep hm hindep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(variance_of_hasLaw_binomial (hlaw j)).2]
    ring

/-- **Exact moments of `j * m_j` for `m_j ~ Bin(N, p_j)`**: `P[j m_j] = j p_j N` and
`Var[j m_j; P] = j² N p_j (1 - p_j)`. -/
theorem integral_and_variance_mul_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {N : ℕ} {p : I}
    (hX : HasLaw X Bin(ℝ, N, p) P) (c : ℝ) :
    P[fun ω ↦ c * X ω] = c * ((p : ℝ) * (N : ℝ)) ∧
    Var[fun ω ↦ c * X ω; P] = c ^ 2 * ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  refine ⟨?_, ?_⟩
  · rw [integral_const_mul, integral_of_hasLaw_binomial hX]
  · rw [variance_const_mul, (variance_of_hasLaw_binomial hX).2]

/-- **Mean and variance of `b₁ = ∑_{j=1}^{j_max} m̃_j` under Binomial `m̃_j ~ Bin(N, p̃_j)`
(Section 4B3, lines 623–626)**. -/
theorem integral_and_variance_sum_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {j_max N : ℕ} {p_tilde : Fin j_max → I}
    {m_tilde : Fin j_max → Ω → ℝ}
    (hlaw : ∀ r, HasLaw (m_tilde r) Bin(ℝ, N, p_tilde r) P)
    (hindep : Pairwise (fun r s ↦ m_tilde r ⟂ᵢ[P] m_tilde s)) :
    P[fun ω ↦ ∑ r : Fin j_max, m_tilde r ω] = ∑ r : Fin j_max, (p_tilde r : ℝ) * (N : ℝ) ∧
    Var[fun ω ↦ ∑ r : Fin j_max, m_tilde r ω; P] =
      ∑ r : Fin j_max, (p_tilde r : ℝ) * (1 - (p_tilde r : ℝ)) * (N : ℝ) := by
  have hm : ∀ r, MemLp (m_tilde r) 2 P := fun r ↦ (variance_of_hasLaw_binomial (hlaw r)).1
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum Finset.univ fun r _ ↦ (hm r).integrable (by norm_num)]
    refine Finset.sum_congr rfl fun r _ ↦ integral_of_hasLaw_binomial (hlaw r)
  · have h := variance_sum_const_mul_of_pairwise_indep (w := fun _ : Fin j_max ↦ (1 : ℝ)) hm hindep
    simp only [one_mul, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [(variance_of_hasLaw_binomial (hlaw r)).2]
    ring

/-! ### Semi-analytic Gaussian threshold inversion (Section 4B4, lines 651–681) -/

/-- **Positive-threshold Binomial inversion (Section 4B4, lines 651–659)**:
given `μ = ⟨χ(ν)⟩ > 0` and variance `σ_sq` with `0 < σ_sq < μ`, setting
`N = μ² / (μ - σ_sq)` and `p₀ = 1 - σ_sq / μ` yields `0 < N`, `0 < p₀ < 1`,
`p₀ = μ / N`, and `σ_sq = μ * (1 - μ / N) = N * p₀ * (1 - p₀)`. -/
theorem binomial_pos_threshold_inversion {μ σ_sq : ℝ} (hσ_pos : 0 < σ_sq) (hlt : σ_sq < μ) :
    let N : ℝ := μ ^ 2 / (μ - σ_sq)
    let p₀ : ℝ := 1 - σ_sq / μ
    0 < N ∧ 0 < p₀ ∧ p₀ < 1 ∧ p₀ = μ / N ∧
      σ_sq = μ * (1 - μ / N) ∧ σ_sq = N * p₀ * (1 - p₀) := by
  have hμ_pos : 0 < μ := lt_trans hσ_pos hlt
  have hdiff_pos : 0 < μ - σ_sq := sub_pos.mpr hlt
  have hN_pos : 0 < μ ^ 2 / (μ - σ_sq) := div_pos (sq_pos_of_pos hμ_pos) hdiff_pos
  have hratio_lt : σ_sq / μ < 1 := (div_lt_one hμ_pos).mpr hlt
  have hratio_pos : 0 < σ_sq / μ := div_pos hσ_pos hμ_pos
  dsimp only
  refine ⟨hN_pos, sub_pos.mpr hratio_lt, by linarith, ?_, ?_, ?_⟩
  · field_simp [hμ_pos.ne', hdiff_pos.ne']
  · field_simp [hμ_pos.ne', hdiff_pos.ne']
    ring
  · field_simp [hμ_pos.ne', hdiff_pos.ne']
    ring

/-- **Negative-threshold Binomial inversion (Section 4B4, lines 673–681)**:
given `μ = ⟨χ(ν)⟩ < 0` and variance `σ_sq` with `0 < σ_sq < -μ`, setting
`N = μ² / (-μ - σ_sq)` and `p_max = 1 + σ_sq / μ` yields `0 < N`, `0 < p_max < 1`,
`p_max = -μ / N`, and `σ_sq = -μ * (1 + μ / N) = N * p_max * (1 - p_max)`. -/
theorem binomial_neg_threshold_inversion {μ σ_sq : ℝ} (hσ_pos : 0 < σ_sq) (hlt : σ_sq < -μ) :
    let N : ℝ := μ ^ 2 / (-μ - σ_sq)
    let p_max : ℝ := 1 + σ_sq / μ
    0 < N ∧ 0 < p_max ∧ p_max < 1 ∧ p_max = -μ / N ∧
      σ_sq = -μ * (1 + μ / N) ∧ σ_sq = N * p_max * (1 - p_max) := by
  have hμ_neg : μ < 0 := by linarith
  have hdiff_pos : 0 < -μ - σ_sq := sub_pos.mpr hlt
  have hN_pos : 0 < μ ^ 2 / (-μ - σ_sq) := div_pos (sq_pos_of_ne_zero hμ_neg.ne) hdiff_pos
  have hdiv_neg : σ_sq / μ < 0 := div_neg_of_pos_of_neg hσ_pos hμ_neg
  have hdiv_gt : -1 < σ_sq / μ := by
    rw [lt_div_iff_of_neg hμ_neg]
    linarith
  dsimp only
  refine ⟨hN_pos, by linarith, by linarith, ?_, ?_, ?_⟩
  · field_simp [hμ_neg.ne, hdiff_pos.ne']
    ring
  · field_simp [hμ_neg.ne, hdiff_pos.ne']
    ring
  · field_simp [hμ_neg.ne, hdiff_pos.ne']
    ring

/-- **Non-existence of a Binomial moment fit at `ν = 0` (line 719)**: when `⟨χ(0)⟩ = 0` and
`σ_χ² > 0`, no `(N, p)` satisfies `p * N = 0` and `N * p * (1 - p) = σ_χ²`. -/
theorem no_binomial_fit_at_zero_mean {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ¬ ∃ (N p : ℝ), p * N = 0 ∧ N * p * (1 - p) = σ_sq := by
  rintro ⟨N, p, hmean, hvar⟩
  have hnp : N * p = 0 := by linarith
  rw [hnp, zero_mul] at hvar
  linarith

/-! ### Hypergeometric-to-Binomial convergence (line 727) -/

/-- Hypergeometric probability mass `(K.choose k) * ((M - K).choose (N - k)) / (M.choose N)` of
drawing `k` successes in `N` draws without replacement from a population of size `M` containing
`K` successes. -/
noncomputable def hypergeomProb (M K N k : ℕ) : ℝ :=
  ((K.choose k : ℝ) * ((M - K).choose (N - k) : ℝ)) / (M.choose N : ℝ)

/-- Definitional unfolding of `hypergeomProb`. -/
theorem hypergeomProb_def (M K N k : ℕ) :
    hypergeomProb M K N k =
      ((K.choose k : ℝ) * ((M - K).choose (N - k) : ℝ)) / (M.choose N : ℝ) := by
  rfl

private lemma choose_mul_factorial_eq_prod (n k : ℕ) :
    (n.choose k : ℝ) * (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hkn : k + 1 ≤ n
    · have hrec : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n k
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, Nat.cast_mul]
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      calc
        (n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
          = ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (k.factorial : ℝ) := by ring
        _ = ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) * (k.factorial : ℝ) := by rw [hrec]
        _ = (n.choose k : ℝ) * (k.factorial : ℝ) * ((n : ℝ) - (k : ℝ)) := by rw [hcast]; ring
    · have hlt : n < k + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.mpr hlt
      symm
      exact Finset.prod_eq_zero hmem (sub_self (n : ℝ))

private lemma tendsto_falling_div_pow {a : ℕ → ℕ} {p : ℝ}
    (ha : Tendsto (fun M : ℕ ↦ (a M : ℝ) / (M : ℝ)) atTop (𝓝 p)) (k : ℕ) :
    Tendsto (fun M : ℕ ↦ (∏ i ∈ Finset.range k, ((a M : ℝ) - (i : ℝ))) / (M : ℝ) ^ k)
      atTop (𝓝 (p ^ k)) := by
  have hprod_eq : ∀ᶠ M : ℕ in atTop,
      (∏ i ∈ Finset.range k, ((a M : ℝ) - (i : ℝ))) / (M : ℝ) ^ k =
        ∏ i ∈ Finset.range k, ((a M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hpow : (M : ℝ) ^ k = ∏ _ ∈ Finset.range k, (M : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp [hM0]
  refine Tendsto.congr' (EventuallyEq.symm hprod_eq) ?_
  have hpow_prod : p ^ k = ∏ _ ∈ Finset.range k, p := by simp
  rw [hpow_prod]
  suffices h : ∀ s : Finset ℕ,
      Tendsto (fun M : ℕ ↦ ∏ i ∈ s, ((a M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ)))
        atTop (𝓝 (∏ _ ∈ s, p)) from h (Finset.range k)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hsub : Tendsto (fun M : ℕ ↦ (i : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (ha.sub hsub).mul ih

/-- **Hypergeometric-to-Binomial limit (line 727)**: for fixed `k ≤ N`, as the population size
`M → ∞` with `K(M) ≤ M` and `K(M) / M → p`, `hypergeomProb M (K M) N k` converges to the
binomial probability mass `(N.choose k) * p^k * (1 - p)^{N - k}`. -/
theorem tendsto_hypergeomProb_binomial {K : ℕ → ℕ} {p : ℝ} {N k : ℕ} (hkN : k ≤ N)
    (hKM : ∀ᶠ M in atTop, K M ≤ M)
    (hp : Tendsto (fun M : ℕ ↦ (K M : ℝ) / (M : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun M : ℕ ↦ hypergeomProb M (K M) N k) atTop
      (𝓝 ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k))) := by
  have hcomp_ratio : Tendsto (fun M : ℕ ↦ ((M - K M : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 (1 - p)) := by
    have heq : ∀ᶠ M : ℕ in atTop,
        ((M - K M : ℕ) : ℝ) / (M : ℝ) = 1 - (K M : ℝ) / (M : ℝ) := by
      filter_upwards [hKM, eventually_gt_atTop 0] with M hle hM
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      rw [Nat.cast_sub hle]
      field_simp [hM0]
    exact Tendsto.congr' (EventuallyEq.symm heq) (tendsto_const_nhds.sub hp)
  have hden_ratio : Tendsto (fun M : ℕ ↦ (M : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ M : ℕ in atTop, (M : ℝ) / (M : ℝ) = 1 := by
      filter_upwards [eventually_gt_atTop 0] with M hM
      exact div_self (Nat.cast_ne_zero.mpr hM.ne')
    exact Tendsto.congr' (EventuallyEq.symm heq) tendsto_const_nhds
  have h1 := tendsto_falling_div_pow hp k
  have h2 := tendsto_falling_div_pow hcomp_ratio (N - k)
  have h3 := tendsto_falling_div_pow hden_ratio N
  have hprod := (h1.mul h2).div h3 (by simp)
  have hscale := hprod.const_mul (N.choose k : ℝ)
  have hchoose_id : (N.choose k : ℝ) * ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) =
      (N.factorial : ℝ) := by
    simpa [mul_assoc] using (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN :
      (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) = (N.factorial : ℝ))
  have heq_main : ∀ᶠ M : ℕ in atTop,
      (N.choose k : ℝ) *
        (((∏ i ∈ Finset.range k, ((K M : ℝ) - (i : ℝ))) / (M : ℝ) ^ k *
          ((∏ i ∈ Finset.range (N - k), (((M - K M : ℕ) : ℝ) - (i : ℝ))) / (M : ℝ) ^ (N - k))) /
          ((∏ i ∈ Finset.range N, ((M : ℝ) - (i : ℝ))) / (M : ℝ) ^ N)) =
        hypergeomProb M (K M) N k := by
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with M hMN hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hpow_split : (M : ℝ) ^ k * (M : ℝ) ^ (N - k) = (M : ℝ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hkN]
    rw [← choose_mul_factorial_eq_prod (K M) k,
      ← choose_mul_factorial_eq_prod (M - K M) (N - k),
      ← choose_mul_factorial_eq_prod M N]
    have hMchoose_pos : (0 : ℝ) < (M.choose N : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hMN)
    have hNfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hkfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkfac_ne : ((N - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
    unfold hypergeomProb
    calc
      (N.choose k : ℝ) *
          ((((K M).choose k : ℝ) * (k.factorial : ℝ) / (M : ℝ) ^ k *
            (((M - K M).choose (N - k) : ℝ) * ((N - k).factorial : ℝ) / (M : ℝ) ^ (N - k))) /
            ((M.choose N : ℝ) * (N.factorial : ℝ) / (M : ℝ) ^ N))
        = (((N.choose k : ℝ) * ((k.factorial : ℝ) * ((N - k).factorial : ℝ))) /
            (N.factorial : ℝ)) *
          (((M : ℝ) ^ N / ((M : ℝ) ^ k * (M : ℝ) ^ (N - k))) *
            (((K M).choose k : ℝ) * ((M - K M).choose (N - k) : ℝ) / (M.choose N : ℝ))) := by
          field_simp [hM0, hMchoose_pos.ne', hNfac_ne, hkfac_ne, hnkfac_ne]
      _ = 1 * (1 * (((K M).choose k : ℝ) * ((M - K M).choose (N - k) : ℝ) / (M.choose N : ℝ))) := by
          rw [hchoose_id, div_self hNfac_ne, hpow_split, div_self (pow_ne_zero N hM0)]
      _ = ((K M).choose k : ℝ) * ((M - K M).choose (N - k) : ℝ) / (M.choose N : ℝ) := by ring
  simpa [mul_assoc] using Tendsto.congr' heq_main hscale

end Papers.arxiv_2507_06255
