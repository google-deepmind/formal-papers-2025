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

public import Papers.arxiv_2510_12038.PositionMarginal

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration

/-!
# Modulo-4 Transition Kernel and Almost-Sure Ergodic Limit of the Markov Additive Model

This file formalizes the modulo-4 residue distribution `(p₀, p₁, p₂, p₃)` of `Poisson(θ)`
increments, the doubly stochastic `4 × 4` transition matrix of the modulo-4 Markov chain `S_n`
with uniform stationary distribution, and the fourth-moment Borel–Cantelli proof of the
almost-sure ergodic limit `T_n / n → 0` as `n → ∞`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».sum_zmod4`: explicit four-term expansion of sums over `ZMod 4`.
* `Papers.«arxiv-2510.12038».mod4Prob`,
  `Papers.«arxiv-2510.12038».poissonMeasure_real_mod4_eq`,
  `Papers.«arxiv-2510.12038».prob_natCast_zmod4_eq_mod4Prob`: modulo-4 residue weights of
  `Poisson(θ)` increments via fourth-root-of-unity generating functions.
* `Papers.«arxiv-2510.12038».maTransitionMatrix`,
  `Papers.«arxiv-2510.12038».maTransitionMatrix_row_sum`,
  `Papers.«arxiv-2510.12038».maTransitionMatrix_col_sum`,
  `Papers.«arxiv-2510.12038».maTransitionMatrix_pos`,
  `Papers.«arxiv-2510.12038».maTransitionMatrix_vecMul_uniform`: doubly stochastic transition
  matrix of `S_n`, strict positivity for `0 < θ`, and uniform stationary probability vector.
* `Papers.«arxiv-2510.12038».indepFun_prefix_curr`,
  `Papers.«arxiv-2510.12038».ae_tendsto_maAdditive_div_nat`: prefix-increment independence and
  almost-sure convergence `T_n / n → 0` for `0 < θ`.

## Source correspondence

Formalizes the ergodic limit in Section 3.1 and the transition kernel in Section 3.2 of
`arXiv:2510.12038v2`:
* Section 3.1 (`Section3.tex` lines 73–77): `maTransitionMatrix_vecMul_uniform`,
  `ae_tendsto_maAdditive_div_nat`.
* Section 3.2 (`\label{eqns: transition_of_Sn}`, `Section3.tex` lines 83–102):
  `mod4Prob`, `poissonMeasure_real_mod4_eq`, `prob_natCast_zmod4_eq_mod4Prob`,
  `maTransitionMatrix`, `maTransitionMatrix_row_sum`, `maTransitionMatrix_col_sum`,
  `maTransitionMatrix_pos`.

## Formalization notes

None.
-/

public section

open scoped NNReal ENNReal Nat ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Modulo-4 Poisson weights and doubly stochastic transition matrix -/

/-- Modulo-4 residue weights `(p₀, p₁, p₂, p₃)` of a `Poisson(θ)` increment. -/
noncomputable def mod4Prob (θ : ℝ) (s : ZMod 4) : ℝ :=
  match s.val with
  | 0 => Real.exp (-θ) / 2 * (Real.cosh θ + Real.cos θ)
  | 1 => Real.exp (-θ) / 2 * (Real.sinh θ + Real.sin θ)
  | 2 => Real.exp (-θ) / 2 * (Real.cosh θ - Real.cos θ)
  | _ => Real.exp (-θ) / 2 * (Real.sinh θ - Real.sin θ)

@[simp]
theorem mod4Prob_zero (θ : ℝ) :
    mod4Prob θ 0 = Real.exp (-θ) / 2 * (Real.cosh θ + Real.cos θ) := by rfl

@[simp]
theorem mod4Prob_one (θ : ℝ) :
    mod4Prob θ 1 = Real.exp (-θ) / 2 * (Real.sinh θ + Real.sin θ) := by rfl

@[simp]
theorem mod4Prob_two (θ : ℝ) :
    mod4Prob θ 2 = Real.exp (-θ) / 2 * (Real.cosh θ - Real.cos θ) := by rfl

@[simp]
theorem mod4Prob_three (θ : ℝ) :
    mod4Prob θ 3 = Real.exp (-θ) / 2 * (Real.sinh θ - Real.sin θ) := by rfl

/-- Summation over `ZMod 4` expands into the four residues `0, 1, 2, 3`. -/
theorem sum_zmod4 {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ s : ZMod 4, f s = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv,
    Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
    Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
    Finset.sum_pair (by decide : (2 : ZMod 4) ≠ 3)]
  ac_rfl

/-- The four weights `mod4Prob θ s` sum to `1` for every real `θ`. -/
@[simp]
theorem sum_mod4Prob (θ : ℝ) : ∑ s : ZMod 4, mod4Prob θ s = 1 := by
  rw [sum_zmod4, mod4Prob_zero, mod4Prob_one, mod4Prob_two, mod4Prob_three]
  have hcs : Real.cosh θ + Real.sinh θ = Real.exp θ := Real.cosh_add_sinh θ
  have hexp : Real.exp (-θ) * Real.exp θ = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp (-θ) * hcs + hexp

private lemma hasSum_poisson_mul_pow (θ : ℝ≥0) (u : ℂ) :
    HasSum (fun k : ℕ ↦ ((poissonMeasure θ).real {k} : ℂ) * u ^ k)
      (Complex.exp (-((θ : ℝ) : ℂ)) * Complex.exp (u * ((θ : ℝ) : ℂ))) := by
  have hexp := (Complex.exp_eq_exp_ℂ ▸
    NormedSpace.expSeries_div_hasSum_exp (u * ((θ : ℝ) : ℂ))).mul_left
      (Complex.exp (-((θ : ℝ) : ℂ)))
  refine hexp.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]
  push_cast
  rw [mul_pow]
  ring

private lemma mod4_char_orthog (s : ZMod 4) (k : ℕ) :
    ((1 : ℂ) / 4) *
      (1 + (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ k +
        (-Complex.I) ^ s.val * Complex.I ^ k +
        Complex.I ^ s.val * (-Complex.I) ^ k) =
      if (k : ZMod 4) = s then 1 else 0 := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hpow_neg1 : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 4) := by
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow, one_mul]
  have hpow_I : Complex.I ^ k = Complex.I ^ (k % 4) := by
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have hpow_negI : (-Complex.I) ^ k = (-Complex.I) ^ (k % 4) := by
    conv_lhs => rw [hdiv]
    have h4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num,
      Complex.I_pow_four, one_mul]
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  have hiff : ((k : ZMod 4) = s) ↔ k % 4 = s.val := by
    constructor
    · intro h; simpa [ZMod.val_natCast] using congr_arg ZMod.val h
    · intro h
      have h1 : ((k % 4 : ℕ) : ZMod 4) = (s.val : ZMod 4) := congr_arg Nat.cast h
      rwa [ZMod.natCast_zmod_val, ← ZMod.val_natCast, ZMod.natCast_zmod_val] at h1
  simp only [hpow_neg1, hpow_I, hpow_negI, hiff]
  have hs : s.val < 4 := s.val_lt
  have hr : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  set a := s.val
  set b := k % 4
  match a, hs, b, hr with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
    norm_num [Complex.ext_iff, pow_three, Complex.I_sq]
  | n + 4, ha, _, _ => omega
  | _, _, m + 4, hb => omega

/-- Under `poissonMeasure θ`, the residue class `{k : ℕ | (k : ZMod 4) = s}` has probability
`mod4Prob θ s`. -/
theorem poissonMeasure_real_mod4_eq (θ : ℝ≥0) (s : ZMod 4) :
    (poissonMeasure θ).real {k : ℕ | (k : ZMod 4) = s} = mod4Prob (θ : ℝ) s := by
  let indC : ℕ → ℂ := fun k ↦ if (k : ZMod 4) = s then 1 else 0
  have hint : Integrable indC (poissonMeasure θ) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun k ↦ by dsimp [indC]; split_ifs <;> simp)
  have hint_eq : ∫ k : ℕ, indC k ∂(poissonMeasure θ) =
      ((poissonMeasure θ).real {k : ℕ | (k : ZMod 4) = s} : ℂ) := by
    have hind : indC = {k : ℕ | (k : ZMod 4) = s}.indicator (fun _ ↦ (1 : ℂ)) := by
      ext k; simp [indC, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hind, integral_indicator MeasurableSet.of_discrete, setIntegral_const,
      Complex.real_smul, mul_one]
  have h1 := hasSum_poisson_mul_pow θ 1
  have h2 := (hasSum_poisson_mul_pow θ (-1)).mul_left ((-1 : ℂ) ^ s.val)
  have h3 := (hasSum_poisson_mul_pow θ Complex.I).mul_left ((-Complex.I) ^ s.val)
  have h4 := (hasSum_poisson_mul_pow θ (-Complex.I)).mul_left (Complex.I ^ s.val)
  have hcomb := (((h1.add h2).add h3).add h4).mul_left ((1 : ℂ) / 4)
  have hcongr :
      (fun k : ℕ ↦ ((poissonMeasure θ).real {k} : ℝ) • indC k) =
        fun k : ℕ ↦ ((1 : ℂ) / 4) *
          ((((poissonMeasure θ).real {k} : ℂ) * (1 : ℂ) ^ k +
            (-1 : ℂ) ^ s.val * (((poissonMeasure θ).real {k} : ℂ) * (-1 : ℂ) ^ k)) +
            (-Complex.I) ^ s.val * (((poissonMeasure θ).real {k} : ℂ) * Complex.I ^ k) +
            Complex.I ^ s.val * (((poissonMeasure θ).real {k} : ℂ) * (-Complex.I) ^ k)) := by
    ext k
    rw [Complex.real_smul]
    dsimp [indC]
    rw [← mod4_char_orthog s k]
    ring
  have htsum : ∫ k : ℕ, indC k ∂(poissonMeasure θ) =
      ((1 : ℂ) / 4) *
        ((Complex.exp (-((θ : ℝ) : ℂ)) * Complex.exp ((1 : ℂ) * ((θ : ℝ) : ℂ)) +
          (-1 : ℂ) ^ s.val *
            (Complex.exp (-((θ : ℝ) : ℂ)) * Complex.exp ((-1 : ℂ) * ((θ : ℝ) : ℂ)))) +
          (-Complex.I) ^ s.val *
            (Complex.exp (-((θ : ℝ) : ℂ)) * Complex.exp (Complex.I * ((θ : ℝ) : ℂ))) +
          Complex.I ^ s.val *
            (Complex.exp (-((θ : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((θ : ℝ) : ℂ)))) := by
    rw [integral_countable hint, hcongr]
    exact hcomb.tsum_eq
  rw [hint_eq] at htsum
  apply Complex.ofReal_injective
  rw [htsum]
  set r : ℝ := (θ : ℝ)
  have he_pos : Complex.exp ((1 : ℂ) * (r : ℂ)) = Complex.cosh (r : ℂ) + Complex.sinh (r : ℂ) := by
    rw [one_mul, ← Complex.ofReal_exp, ← Real.cosh_add_sinh, Complex.ofReal_add,
      Complex.ofReal_cosh, Complex.ofReal_sinh]
  have he_neg :
      Complex.exp ((-1 : ℂ) * (r : ℂ)) = Complex.cosh (r : ℂ) - Complex.sinh (r : ℂ) := by
    have hsub : Real.cosh r - Real.sinh r = Real.exp (-r) := by
      have h1 := Real.cosh_add_sinh (-r)
      rw [Real.cosh_neg, Real.sinh_neg] at h1; linarith
    rw [neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← hsub, Complex.ofReal_sub,
      Complex.ofReal_cosh, Complex.ofReal_sinh]
  have he_I : Complex.exp (Complex.I * (r : ℂ)) =
      Complex.cos (r : ℂ) + Complex.sin (r : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have he_negI :
      Complex.exp (-Complex.I * (r : ℂ)) =
        Complex.cos (r : ℂ) - Complex.sin (r : ℂ) * Complex.I := by
    have hrew : -Complex.I * (r : ℂ) = (-(r : ℂ)) * Complex.I := by ring
    rw [hrew, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [he_pos, he_neg, he_I, he_negI]
  have hs_lt : s.val < 4 := s.val_lt
  have hs_eq : (s.val : ZMod 4) = s := ZMod.natCast_zmod_val s
  rw [← hs_eq]
  match hv : s.val, hs_lt with
  | 0, _ =>
    rw [show ((0 : ℕ) : ZMod 4) = 0 from rfl, mod4Prob_zero, show (0 : ZMod 4).val = 0 from rfl]
    push_cast; ring
  | 1, _ =>
    rw [show ((1 : ℕ) : ZMod 4) = 1 from rfl, mod4Prob_one, show (1 : ZMod 4).val = 1 from rfl]
    push_cast
    linear_combination -(Complex.exp (-(r : ℂ)) * Complex.sin (r : ℂ) / 2) * Complex.I_sq
  | 2, _ =>
    rw [show ((2 : ℕ) : ZMod 4) = 2 from rfl, mod4Prob_two, show (2 : ZMod 4).val = 2 from rfl]
    push_cast
    linear_combination (Complex.exp (-(r : ℂ)) * Complex.cos (r : ℂ) / 2) * Complex.I_sq
  | 3, _ =>
    rw [show ((3 : ℕ) : ZMod 4) = 3 from rfl, mod4Prob_three, show (3 : ZMod 4).val = 3 from rfl]
    push_cast
    linear_combination -(Complex.exp (-(r : ℂ)) * Complex.sin (r : ℂ) / 2) * Complex.I_pow_four
  | n + 4, h => omega

/-- For any `Poisson(θ)` random variable `X`, `P.real {ω | (X ω : ZMod 4) = s} = mod4Prob θ s`. -/
theorem prob_natCast_zmod4_eq_mod4Prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure θ) P) (s : ZMod 4) :
    P.real {ω | (X ω : ZMod 4) = s} = mod4Prob (θ : ℝ) s := by
  have hpre : {ω | (X ω : ZMod 4) = s} = X ⁻¹' {k : ℕ | (k : ZMod 4) = s} := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.of_discrete,
    hX.map_eq, ← measureReal_def, poissonMeasure_real_mod4_eq]

/-- Every residue weight `mod4Prob θ s` is strictly positive for `0 < θ`. -/
theorem mod4Prob_pos {θ : ℝ} (hθ : 0 < θ) (s : ZMod 4) : 0 < mod4Prob θ s := by
  let θ₀ : ℝ≥0 := ⟨θ, hθ.le⟩
  have hθ₀ : (θ₀ : ℝ) = θ := rfl
  rw [← hθ₀, ← poissonMeasure_real_mod4_eq θ₀ s]
  have hmem : s.val ∈ {k : ℕ | (k : ZMod 4) = s} := by simp [Set.mem_ofPred_eq]
  have hpos : 0 < (poissonMeasure θ₀).real {s.val} :=
    poissonMeasure_real_singleton_pos s.val (by exact_mod_cast hθ)
  exact hpos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem))

/-- Every residue weight `mod4Prob θ s` is non-negative for `0 ≤ θ`. -/
theorem mod4Prob_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (s : ZMod 4) : 0 ≤ mod4Prob θ s := by
  let θ₀ : ℝ≥0 := ⟨θ, hθ⟩
  have hθ₀ : (θ₀ : ℝ) = θ := rfl
  rw [← hθ₀, ← poissonMeasure_real_mod4_eq θ₀ s]
  exact measureReal_nonneg

/-- Transition probability matrix `P_{s', s} = mod4Prob θ (s - s')` of the modulo-4 Markov chain
`S_n`. -/
noncomputable def maTransitionMatrix (θ : ℝ) : Matrix (ZMod 4) (ZMod 4) ℝ :=
  Matrix.of fun s' s ↦ mod4Prob θ (s - s')

@[simp]
theorem maTransitionMatrix_apply (θ : ℝ) (s' s : ZMod 4) :
    maTransitionMatrix θ s' s = mod4Prob θ (s - s') := by rfl

/-- Every row of `maTransitionMatrix θ` sums to `1`. -/
theorem maTransitionMatrix_row_sum (θ : ℝ) (s' : ZMod 4) :
    ∑ s : ZMod 4, maTransitionMatrix θ s' s = 1 := by
  simp only [maTransitionMatrix_apply]
  exact ((Equiv.subRight s').sum_comp (mod4Prob θ)).trans (sum_mod4Prob θ)

/-- Every column of `maTransitionMatrix θ` sums to `1` (`maTransitionMatrix θ` is doubly
stochastic). -/
theorem maTransitionMatrix_col_sum (θ : ℝ) (s : ZMod 4) :
    ∑ s' : ZMod 4, maTransitionMatrix θ s' s = 1 := by
  simp only [maTransitionMatrix_apply]
  exact ((Equiv.subLeft s).sum_comp (mod4Prob θ)).trans (sum_mod4Prob θ)

/-- For `0 < θ`, every entry of `maTransitionMatrix θ` is strictly positive. -/
theorem maTransitionMatrix_pos {θ : ℝ} (hθ : 0 < θ) (s' s : ZMod 4) :
    0 < maTransitionMatrix θ s' s :=
  mod4Prob_pos hθ (s - s')

/-- The uniform probability vector `(1 / 4, 1 / 4, 1 / 4, 1 / 4)` on `ZMod 4` is stationary for
`maTransitionMatrix θ`. -/
theorem maTransitionMatrix_vecMul_uniform (θ : ℝ) :
    Matrix.vecMul (fun _ : ZMod 4 ↦ (1 / 4 : ℝ)) (maTransitionMatrix θ) =
      fun _ : ZMod 4 ↦ (1 / 4 : ℝ) := by
  ext s
  simp only [Matrix.vecMul, dotProduct, ← Finset.mul_sum, maTransitionMatrix_col_sum, mul_one]

/-! ### Fourth-moment Borel–Cantelli proof of `T_n / n → 0` a.s. -/

private lemma neg_one_real_pow_zmod4 (m : ℕ) :
    (-1 : ℝ) ^ ((m : ZMod 4).val) = (-1 : ℝ) ^ m := by
  rw [ZMod.val_natCast]; conv_rhs => rw [← Nat.div_add_mod m 4]
  have h4 : (-1 : ℝ) ^ 4 = 1 := by norm_num
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

private lemma integral_neg_one_pow_poisson (θ : ℝ≥0) :
    ∫ k : ℕ, (-1 : ℝ) ^ k ∂(poissonMeasure θ) = Real.exp (-2 * (θ : ℝ)) := by
  have hint : Integrable (fun k : ℕ ↦ (-1 : ℝ) ^ k) (poissonMeasure θ) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [integral_countable hint]
  have hsum :
      HasSum (fun k : ℕ ↦ (poissonMeasure θ).real {k} • (-1 : ℝ) ^ k)
        (Real.exp (-2 * (θ : ℝ))) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (-(θ : ℝ))).mul_left (Real.exp (-(θ : ℝ)))
    convert hexp using 1
    · ext k; rw [poissonMeasure_real_singleton, smul_eq_mul, neg_pow]; ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; ring_nf
  exact hsum.tsum_eq

/-- Independence of the prefix `(N i)_{i < n}` from `N n` under i.i.d. `Poisson(θ)` increments. -/
theorem indepFun_prefix_curr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → Ω → ℕ} {θ : ℝ≥0} (hInd : iIndepFun N P)
    (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P) (n : ℕ) :
    IndepFun (fun ω (i : Fin n) ↦ N i.1 ω) (N n) P := by
  have h := hInd.indepFun_finset₀ (Finset.range n) {n} (by simp) (fun j ↦ (hLaw j).aemeasurable)
  let emb : (Finset.range n → ℕ) → (Fin n → ℕ) :=
    fun g i ↦ g ⟨i.1, Finset.mem_range.mpr i.2⟩
  let prj : (({n} : Finset ℕ) → ℕ) → ℕ := fun g ↦ g ⟨n, Finset.mem_singleton_self n⟩
  exact h.comp (Measurable.of_discrete : Measurable emb) (Measurable.of_discrete : Measurable prj)

/-- Under i.i.d. `Poisson(θ)` increments with `0 < θ`, the scaled additive functional
`maAdditive N n ω / n` converges almost surely to `0` as `n → ∞`. -/
theorem ae_tendsto_maAdditive_div_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (hθ : 0 < (θ : ℝ)) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (maAdditive N n ω : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_poisson hLaw
  set r : ℝ := Real.exp (-2 * (θ : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let D : ℕ → Ω → ℝ := fun j ω ↦ (-1 : ℝ) ^ (maState N j ω).val
  let gξ : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k - r
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, gξ (N j ω) * D j ω
  have hD_eq : ∀ j ω, D j ω = (-1 : ℝ) ^ (∑ i ∈ Finset.range j, N i ω) := fun j ω ↦ by
    dsimp [D]; rw [maState_def]; exact neg_one_real_pow_zmod4 _
  have hD_sq : ∀ j ω, D j ω ^ 2 = 1 := fun j ω ↦ by
    dsimp [D]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hD_succ : ∀ j ω, D (j + 1) ω = (-1 : ℝ) ^ (N j ω) * D j ω := fun j ω ↦ by
    rw [hD_eq, hD_eq, Finset.sum_range_succ, pow_add]; ring
  have htele : ∀ n ω, S n ω = (D n ω - 1) + (1 - r) * (maAdditive N n ω : ℝ) := by
    intro n ω; induction n with
    | zero => simp [S, D]
    | succ n ih =>
      simp only [S, Finset.sum_range_succ] at ih ⊢
      rw [ih, maAdditive_succ]; push_cast
      have hu : gξ (N n ω) * D n ω = (D (n + 1) ω - D n ω) + (1 - r) * D n ω := by
        dsimp [gξ]; rw [hD_succ]; ring
      dsimp [D] at hu ⊢; linarith
  have hpow_mean : ∀ j, ∫ ω, (-1 : ℝ) ^ (N j ω) ∂P = r := fun j ↦ by
    have hf : (fun ω ↦ (-1 : ℝ) ^ (N j ω)) = (fun k : ℕ ↦ (-1 : ℝ) ^ k) ∘ N j := rfl
    have hint : Integrable (fun k : ℕ ↦ (-1 : ℝ) ^ k) (poissonMeasure θ) :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    rw [hf, (hLaw j).integral_comp hint.aestronglyMeasurable, integral_neg_one_pow_poisson]
  have hξ_mean : ∀ j, ∫ ω, gξ (N j ω) ∂P = 0 := fun j ↦ by
    have hint : Integrable (fun ω ↦ (-1 : ℝ) ^ (N j ω)) P :=
      Integrable.of_bound
        ((Measurable.of_discrete : Measurable fun k : ℕ ↦ (-1 : ℝ) ^ k).comp_aemeasurable
          (hLaw j).aemeasurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    dsimp [gξ]
    rw [integral_sub hint (integrable_const r), hpow_mean, integral_const,
      probReal_univ, one_smul, sub_self]
  let dPre : ∀ n, (Fin n → ℕ) → ℝ := fun n g ↦ (-1 : ℝ) ^ (∑ i : Fin n, g i)
  let sPre : ∀ n, (Fin n → ℕ) → ℝ := fun n g ↦
    ∑ j : Fin n, gξ (g j) * (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (· < j), g i)
  have hD_pre : ∀ n ω, D n ω = dPre n (fun i ↦ N i.1 ω) := fun n ω ↦ by
    rw [hD_eq]; dsimp [dPre]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ N i ω) n]
  have hS_pre : ∀ n ω, S n ω = sPre n (fun i ↦ N i.1 ω) := fun n ω ↦ by
    dsimp [S, sPre]; rw [← Fin.sum_univ_eq_sum_range (fun j ↦ gξ (N j ω) * D j ω) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hD_eq]; congr 2
    have hfilt : Finset.univ.filter (· < j) =
        (Finset.range j.1).attach.map
          ⟨fun i ↦ ⟨i.1, lt_trans (Finset.mem_range.mp i.2) j.2⟩,
            fun _ _ hab ↦ Subtype.ext (congr_arg Fin.val hab)⟩ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists]
      exact ⟨fun hm ↦ ⟨m.1, Finset.mem_range.mpr hm, Fin.ext rfl⟩,
        fun ⟨_, ha, h⟩ ↦ h ▸ Finset.mem_range.mp ha⟩
    rw [hfilt, Finset.sum_map]
    exact (Finset.sum_attach (Finset.range j.1) (fun i ↦ N i ω)).symm
  have hae_pre : ∀ n, AEMeasurable (fun ω (i : Fin n) ↦ N i.1 ω) P := fun n ↦
    aemeasurable_pi_iff.mpr fun i ↦ (hLaw i.1).aemeasurable
  have hgξ_bdd : ∀ k : ℕ, |gξ k| ≤ 2 := fun k ↦ by
    dsimp [gξ]
    have hb := abs_sub ((-1 : ℝ) ^ k) r
    rw [show |(-1 : ℝ) ^ k| = 1 by simp, abs_of_pos hr_pos] at hb; linarith
  have hsPre_bdd : ∀ n g, |sPre n g| ≤ 2 * (n : ℝ) := fun n g ↦ by
    dsimp [sPre]
    calc |∑ j : Fin n, gξ (g j) * (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (· < j), g i)|
        ≤ ∑ j : Fin n, |gξ (g j) * (-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (· < j), g i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, show |(-1 : ℝ) ^ (∑ i ∈ Finset.univ.filter (· < j), g i)| = 1 by simp,
            mul_one]; exact hgξ_bdd _
      _ = 2 * (n : ℝ) := by simp [mul_comm]
  have hdPre_bdd : ∀ n g, |dPre n g| ≤ 1 := fun _ _ ↦ by simp [dPre]
  have hint_prod : ∀ n (F : (Fin n → ℕ) → ℝ) (G : ℕ → ℝ) (BF BG : ℝ),
      0 ≤ BF → (∀ g, |F g| ≤ BF) → (∀ k, |G k| ≤ BG) →
      Integrable (fun ω ↦ F (fun i ↦ N i.1 ω) * G (N n ω)) P ∧
      ∫ ω, F (fun i ↦ N i.1 ω) * G (N n ω) ∂P =
        (∫ ω, F (fun i ↦ N i.1 ω) ∂P) * (∫ ω, G (N n ω) ∂P) := by
    intro n F G BF BG hBF0 hBF hBG
    have hF_ae := (Measurable.of_discrete : Measurable F).comp_aemeasurable (hae_pre n)
    have hG_ae := (Measurable.of_discrete : Measurable G).comp_aemeasurable (hLaw n).aemeasurable
    refine ⟨Integrable.of_bound (hF_ae.aestronglyMeasurable.mul hG_ae.aestronglyMeasurable)
      (BF * BG) (Filter.Eventually.of_forall fun ω ↦ ?_), ?_⟩
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hBF _) (hBG _) (abs_nonneg _) hBF0
    · exact ((indepFun_prefix_curr hInd hLaw n).comp
        (Measurable.of_discrete : Measurable F)
        (Measurable.of_discrete : Measurable G)).integral_mul_eq_mul_integral
        hF_ae.aestronglyMeasurable hG_ae.aestronglyMeasurable
  have hgξ_pow_bdd : ∀ (p : ℕ) (k : ℕ), |gξ k ^ p| ≤ 2 ^ p := fun p k ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgξ_bdd k) p
  have hSD_bound : ∀ n, 0 ≤ ∫ ω, S n ω * D n ω ∂P ∧ ∫ ω, S n ω * D n ω ∂P ≤ 1 + r := by
    intro n; induction n with
    | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty, zero_mul, integral_zero]
      exact ⟨le_rfl, by linarith⟩
    | succ n ih =>
      have hp1 := hint_prod n (fun g ↦ sPre n g * dPre n g) (fun k ↦ (-1 : ℝ) ^ k) (2 * n) 1
        (by positivity) (fun g ↦ by
          rw [abs_mul]
          nlinarith [hsPre_bdd n g, hdPre_bdd n g, abs_nonneg (sPre n g), abs_nonneg (dPre n g)])
        (fun _ ↦ by simp)
      have hp2 := hint_prod n (fun _ ↦ 1) (fun k ↦ 1 - r * (-1 : ℝ) ^ k) 1 (1 + r)
        (by norm_num) (fun _ ↦ by norm_num) (fun k ↦ by
          have hb := abs_sub (1 : ℝ) (r * (-1 : ℝ) ^ k)
          rw [abs_one, abs_mul, abs_of_pos hr_pos, show |(-1 : ℝ) ^ k| = 1 by simp, mul_one] at hb
          exact hb)
      have hexp_eq : ∀ ω, S (n + 1) ω * D (n + 1) ω =
          (sPre n (fun i ↦ N i.1 ω) * dPre n (fun i ↦ N i.1 ω)) * (-1 : ℝ) ^ (N n ω) +
            (1 : ℝ) * (1 - r * (-1 : ℝ) ^ (N n ω)) := by
        intro ω
        have hS1 : S (n + 1) ω = S n ω + gξ (N n ω) * D n ω := by simp [S, Finset.sum_range_succ]
        rw [hS1, hD_succ, ← hS_pre, ← hD_pre]
        have hpown : ((-1 : ℝ) ^ (N n ω)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        dsimp [gξ]; linear_combination (gξ (N n ω) * (-1 : ℝ) ^ (N n ω)) * hD_sq n ω + hpown
      simp_rw [hexp_eq]
      rw [integral_add hp1.1 hp2.1, hp1.2, hp2.2]
      simp_rw [← hS_pre, ← hD_pre]
      have hpow_i : Integrable (fun ω ↦ (-1 : ℝ) ^ (N n ω)) P := by
        simpa using (hint_prod n (fun _ ↦ 1) (fun k ↦ (-1 : ℝ) ^ k) 1 1 (by norm_num)
          (fun _ ↦ by norm_num) (fun _ ↦ by simp)).1
      have hR_val : ∫ ω, (1 - r * (-1 : ℝ) ^ (N n ω)) ∂P = 1 - r ^ 2 := by
        rw [integral_sub (integrable_const 1) (hpow_i.const_mul r), integral_const,
          probReal_univ, one_smul, integral_const_mul, hpow_mean, sq]
      rw [hpow_mean, integral_const, probReal_univ, one_smul, one_mul, hR_val]
      exact ⟨by nlinarith [ih.1, hr_pos, hr_lt], by nlinarith [ih.2, hr_pos, hr_lt]⟩
  have hS2_bound : ∀ n, ∫ ω, S n ω ^ 2 ∂P ≤ 4 * (n : ℝ) := by
    intro n; induction n with
    | zero => simp [S]
    | succ n ih =>
      have hp0 := hint_prod n (fun g ↦ sPre n g ^ 2) (fun _ ↦ 1) ((2 * n) ^ 2) 1 (by positivity)
        (fun g ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsPre_bdd n g) 2)
        (fun _ ↦ by norm_num)
      have hp1 := hint_prod n (fun g ↦ 2 * sPre n g * dPre n g) gξ (4 * n) 2 (by positivity)
        (fun g ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [hsPre_bdd n g, hdPre_bdd n g, abs_nonneg (sPre n g), abs_nonneg (dPre n g)])
        hgξ_bdd
      have hp2 := hint_prod n (fun _ ↦ 1) (fun k ↦ gξ k ^ 2) 1 (2 ^ 2) (by norm_num)
        (fun _ ↦ by norm_num) (hgξ_pow_bdd 2)
      have hi12 : Integrable (fun ω ↦
          (2 * sPre n (fun i ↦ N i.1 ω) * dPre n (fun i ↦ N i.1 ω)) * gξ (N n ω) +
            (1 : ℝ) * (gξ (N n ω) ^ 2)) P := hp1.1.add hp2.1
      have hexp_eq : ∀ ω, S (n + 1) ω ^ 2 =
          sPre n (fun i ↦ N i.1 ω) ^ 2 * 1 +
            ((2 * sPre n (fun i ↦ N i.1 ω) * dPre n (fun i ↦ N i.1 ω)) * gξ (N n ω) +
              (1 : ℝ) * (gξ (N n ω) ^ 2)) := by
        intro ω
        have hS1 : S (n + 1) ω = S n ω + gξ (N n ω) * D n ω := by simp [S, Finset.sum_range_succ]
        rw [hS1, ← hS_pre, ← hD_pre]; linear_combination (gξ (N n ω) ^ 2) * hD_sq n ω
      simp_rw [hexp_eq]
      rw [integral_add hp0.1 hi12, integral_add hp1.1 hp2.1, hp0.2, hp1.2, hp2.2]
      have hξ2_le : ∫ ω, gξ (N n ω) ^ 2 ∂P ≤ 4 :=
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const 4) (Filter.Eventually.of_forall fun ω ↦ by
            have hb := hgξ_bdd (N n ω); nlinarith [abs_nonneg (gξ (N n ω)),
              sq_abs (gξ (N n ω))])).trans (by simp)
      simp_rw [← hS_pre]
      rw [hξ_mean n, mul_zero, zero_add, integral_const, probReal_univ, one_smul, mul_one,
        one_mul]
      push_cast; linarith
  have hS4_bound : ∀ n, ∫ ω, S n ω ^ 4 ∂P ≤ 80 * (n : ℝ) ^ 2 := by
    intro n; induction n with
    | zero => simp [S]
    | succ n ih =>
      have hp0 := hint_prod n (fun g ↦ sPre n g ^ 4) (fun _ ↦ 1) ((2 * n) ^ 4) 1 (by positivity)
        (fun g ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsPre_bdd n g) 4)
        (fun _ ↦ by norm_num)
      have hp1 := hint_prod n (fun g ↦ 4 * sPre n g ^ 3 * dPre n g) gξ (4 * (2 * n) ^ 3) 2
        (by positivity) (fun g ↦ by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          have hp := pow_le_pow_left₀ (abs_nonneg _) (hsPre_bdd n g) 3
          calc 4 * |sPre n g| ^ 3 * |dPre n g| ≤ 4 * (2 * n) ^ 3 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) (hdPre_bdd n g)
                  (abs_nonneg _) (by positivity)
            _ = 4 * (2 * n) ^ 3 := mul_one _) hgξ_bdd
      have hp2 := hint_prod n (fun g ↦ 6 * sPre n g ^ 2) (fun k ↦ gξ k ^ 2) (6 * (2 * n) ^ 2)
        (2 ^ 2) (by positivity) (fun g ↦ by
          rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hsPre_bdd n g) 2)
            (by norm_num)) (hgξ_pow_bdd 2)
      have hp3 := hint_prod n (fun g ↦ 4 * (sPre n g * dPre n g)) (fun k ↦ gξ k ^ 3) (8 * n)
        (2 ^ 3) (by positivity) (fun g ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          nlinarith [hsPre_bdd n g, hdPre_bdd n g, abs_nonneg (sPre n g), abs_nonneg (dPre n g)])
        (hgξ_pow_bdd 3)
      have hp4 := hint_prod n (fun _ ↦ 1) (fun k ↦ gξ k ^ 4) 1 (2 ^ 4) (by norm_num)
        (fun _ ↦ by norm_num) (hgξ_pow_bdd 4)
      have hi34 : Integrable (fun ω ↦
          (4 * (sPre n (fun i ↦ N i.1 ω) * dPre n (fun i ↦ N i.1 ω))) * (gξ (N n ω) ^ 3) +
            (1 : ℝ) * (gξ (N n ω) ^ 4)) P := hp3.1.add hp4.1
      have hi234 : Integrable (fun ω ↦
          (6 * sPre n (fun i ↦ N i.1 ω) ^ 2) * (gξ (N n ω) ^ 2) +
            ((4 * (sPre n (fun i ↦ N i.1 ω) * dPre n (fun i ↦ N i.1 ω))) * (gξ (N n ω) ^ 3) +
              (1 : ℝ) * (gξ (N n ω) ^ 4))) P := hp2.1.add hi34
      have hi1234 : Integrable (fun ω ↦
          (4 * sPre n (fun i ↦ N i.1 ω) ^ 3 * dPre n (fun i ↦ N i.1 ω)) * gξ (N n ω) +
            ((6 * sPre n (fun i ↦ N i.1 ω) ^ 2) * (gξ (N n ω) ^ 2) +
              ((4 * (sPre n (fun i ↦ N i.1 ω) * dPre n (fun i ↦ N i.1 ω))) * (gξ (N n ω) ^ 3) +
                (1 : ℝ) * (gξ (N n ω) ^ 4)))) P := hp1.1.add hi234
      have hexp_eq : ∀ ω, S (n + 1) ω ^ 4 =
          sPre n (fun i ↦ N i.1 ω) ^ 4 * 1 +
            ((4 * sPre n (fun i ↦ N i.1 ω) ^ 3 * dPre n (fun i ↦ N i.1 ω)) * gξ (N n ω) +
              ((6 * sPre n (fun i ↦ N i.1 ω) ^ 2) * (gξ (N n ω) ^ 2) +
                ((4 * (sPre n (fun i ↦ N i.1 ω) * dPre n (fun i ↦ N i.1 ω))) *
                  (gξ (N n ω) ^ 3) + (1 : ℝ) * (gξ (N n ω) ^ 4)))) := by
        intro ω
        have hS1 : S (n + 1) ω = S n ω + gξ (N n ω) * D n ω := by simp [S, Finset.sum_range_succ]
        rw [hS1, ← hS_pre, ← hD_pre]
        linear_combination
          (4 * S n ω * D n ω * gξ (N n ω) ^ 3 + 6 * S n ω ^ 2 * gξ (N n ω) ^ 2 +
            gξ (N n ω) ^ 4 * (D n ω ^ 2 + 1)) * hD_sq n ω
      simp_rw [hexp_eq]
      rw [integral_add hp0.1 hi1234, integral_add hp1.1 hi234,
        integral_add hp2.1 hi34, integral_add hp3.1 hp4.1,
        hp0.2, hp1.2, hp2.2, hp3.2, hp4.2]
      simp_rw [← hS_pre, ← hD_pre]
      have ht2_g : 0 ≤ ∫ ω, gξ (N n ω) ^ 2 ∂P ∧ ∫ ω, gξ (N n ω) ^ 2 ∂P ≤ 4 :=
        ⟨integral_nonneg fun _ ↦ sq_nonneg _,
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const 4) (Filter.Eventually.of_forall fun ω ↦ by
              have hb := hgξ_bdd (N n ω); nlinarith [abs_nonneg (gξ (N n ω)),
                sq_abs (gξ (N n ω))])).trans (by simp)⟩
      have ht3_i : Integrable (fun ω ↦ gξ (N n ω) ^ 3) P := by
        simpa using (hint_prod n (fun _ ↦ 1) (fun k ↦ gξ k ^ 3) 1 (2 ^ 3) (by norm_num)
          (fun _ ↦ by norm_num) (hgξ_pow_bdd 3)).1
      have ht3_ub : ∫ ω, gξ (N n ω) ^ 3 ∂P ≤ 8 :=
        (integral_mono ht3_i (integrable_const 8) fun ω ↦
          (le_abs_self _).trans ((hgξ_pow_bdd 3 _).trans (by norm_num))).trans (by simp)
      have ht4 : ∫ ω, gξ (N n ω) ^ 4 ∂P ≤ 16 :=
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
          (integrable_const 16) (Filter.Eventually.of_forall fun ω ↦ by
            have hp := (hgξ_pow_bdd 4 (N n ω)).trans (by norm_num : (2 : ℝ) ^ 4 ≤ 16)
            rwa [abs_of_nonneg (by positivity)] at hp)).trans (by simp)
      rw [hξ_mean n, mul_zero, zero_add, integral_const, probReal_univ, one_smul, mul_one,
        one_mul, integral_const_mul 6 _, integral_const_mul 4 _]
      have hsd := hSD_bound n
      have hs2 := hS2_bound n
      have hnn2 : 0 ≤ 6 * ∫ ω, S n ω ^ 2 ∂P :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hprod2 : (6 * ∫ ω, S n ω ^ 2 ∂P) * ∫ ω, gξ (N n ω) ^ 2 ∂P ≤ 96 * (n : ℝ) := by
        nlinarith [ht2_g.1, ht2_g.2, hs2]
      have hprod3 : (4 * ∫ ω, S n ω * D n ω ∂P) * ∫ ω, gξ (N n ω) ^ 3 ∂P ≤ 64 := by
        nlinarith [hsd.1, hsd.2, hr_lt, ht3_ub]
      push_cast
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  have hBC_step : ∀ k : ℕ,
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |S n ω| / (n : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    set ε : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun n ↦ {ω | ε < |S n ω| / (n : ℝ)}
    have hE_zero : E 0 = ∅ := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Nat.cast_zero, div_zero, Set.mem_empty_iff_false,
        iff_false, not_lt]; exact hε.le
    have hmeas_bound : ∀ n : ℕ, 1 ≤ n →
        P (E n) ≤ ENNReal.ofReal ((80 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsub : E n ⊆ {ω | (ε * (n : ℝ)) ^ 4 ≤ S n ω ^ 4} := by
        intro ω hω
        simp only [E, Set.mem_ofPred_eq, lt_div_iff₀ hn_pos] at hω
        simp only [Set.mem_ofPred_eq]
        have hsq_abs : |S n ω| ^ 2 = S n ω ^ 2 := sq_abs (S n ω)
        calc (ε * (n : ℝ)) ^ 4 ≤ |S n ω| ^ 4 := pow_le_pow_left₀ (by positivity) hω.le 4
          _ = (|S n ω| ^ 2) ^ 2 := by ring
          _ = (S n ω ^ 2) ^ 2 := by rw [hsq_abs]
          _ = S n ω ^ 4 := by ring
      have hintS4 : Integrable (fun ω ↦ S n ω ^ 4) P := by
        have heq : (fun ω ↦ S n ω ^ 4) = fun ω ↦ sPre n (fun i ↦ N i.1 ω) ^ 4 * 1 := by
          ext ω; simp [hS_pre]
        rw [heq]
        exact (hint_prod n (fun g ↦ sPre n g ^ 4) (fun _ ↦ 1) ((2 * n) ^ 4) 1 (by positivity)
          (fun g ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsPre_bdd n g) 4)
          (fun _ ↦ by norm_num)).1
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ by positivity) hintS4 ((ε * (n : ℝ)) ^ 4)
      have hc_pos : 0 < (ε * (n : ℝ)) ^ 4 := by positivity
      have hPr_le :
          P.real {ω | (ε * (n : ℝ)) ^ 4 ≤ S n ω ^ 4} ≤ (80 / ε ^ 4) * (1 / (n : ℝ) ^ 2) := by
        have hrew : 80 * (n : ℝ) ^ 2 / (ε * (n : ℝ)) ^ 4 =
            (80 / ε ^ 4) * (1 / (n : ℝ) ^ 2) := by field_simp [hε.ne', hn_pos.ne']
        rw [← hrew, le_div_iff₀' hc_pos]
        exact hmarkov.trans (hS4_bound n)
      calc P (E n) ≤ P {ω | (ε * (n : ℝ)) ^ 4 ≤ S n ω ^ 4} := measure_mono hsub
        _ = ENNReal.ofReal (P.real {ω | (ε * (n : ℝ)) ^ 4 ≤ S n ω ^ 4}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ((80 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) := ENNReal.ofReal_le_ofReal hPr_le
    have hsum_fin : ∑' n : ℕ, P (E n) ≠ ∞ := by
      have hsum_real : Summable (fun n : ℕ ↦ (80 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) :=
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (80 / ε ^ 4)
      have hle_b : ∀ n, P (E n) ≤ ENNReal.ofReal ((80 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) := by
        intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hE_zero]
        · exact hmeas_bound n hn
      have hlt : ∑' n : ℕ, P (E n) ≤
          ∑' n : ℕ, ENNReal.ofReal ((80 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) := by
        gcongr with n; exact hle_b n
      have hfin : ∑' n : ℕ, ENNReal.ofReal ((80 / ε ^ 4) * (1 / (n : ℝ) ^ 2)) < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
        exact ENNReal.ofReal_lt_top
      exact (hlt.trans_lt hfin).ne
    have hlim0 := measure_limsup_atTop_eq_zero hsum_fin
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hlim0
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hω
    push Not at hω
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_iUnion, E,
      Set.mem_ofPred_eq]
    intro m
    obtain ⟨b, hmb, hb⟩ := hω m
    exact ⟨b, hmb, hb⟩
  have hae_S : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ S n ω / (n : ℝ)) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hBC_step] with ω hω
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hk_le : 1 / ((k + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hk
      push_cast; linarith
    filter_upwards [hω k] with n hn
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.dist_eq, sub_zero, abs_div, hn_abs]
    exact hn.trans_lt hk_le
  filter_upwards [hae_S] with ω hω
  have hDn : Tendsto (fun n : ℕ ↦ (D n ω - 1) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_div, hn_abs]
    gcongr
    have h1 : |D n ω| = 1 := by simp [D]
    have h2 := abs_sub (D n ω) 1
    rw [h1, abs_one] at h2; linarith
  have hcomb :
      Tendsto (fun n : ℕ ↦ (1 / (1 - r)) * (S n ω / (n : ℝ) - (D n ω - 1) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa using (hω.sub hDn).const_mul (1 / (1 - r))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1r : 1 - r ≠ 0 := by linarith
  have ht := htele n ω
  field_simp [hn0, h1r]
  linarith

end Papers.arxiv_2510_12038
