module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Gürbüz, Aytül Gökçe, and Mahmut
   Modanlı, "A comprehensive numerical investigation of a coupled mathematical model of neuronal
   excitability", arXiv:2501.18013v1, https://arxiv.org/abs/2501.18013. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18013.Model
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.NormNum

/-!
# Explicit Finite Difference Scheme and Stability Estimates (Section 4)

Formalization of the discrete `L_{2,τ}` Hilbert-space norm on uniform grids `W̄^τ`, the
explicit Euler finite difference scheme Eq. (24), and the stability estimates of Theorem 4
(Section 4, lines 485–608) of Burcu Gürbüz, Aytül Gökçe, and Mahmut
Modanlı, *A comprehensive numerical investigation of a coupled mathematical model of neuronal
excitability* (`arXiv:2501.18013v1`), together with explicit counterexamples to the unguarded
literal claims Eq. (29) and Theorem 4(ii) (Eq. (35)).

## Main declarations

- **Uniform grid `W^τ` and Hilbert space `L_{2,τ}` (Eq. (22))**:
  `Papers.arxiv_2501_18013.gridPoint`, `Papers.arxiv_2501_18013.discreteL2τNorm`,
  `Papers.arxiv_2501_18013.discreteL2τNorm_def`,
  `Papers.arxiv_2501_18013.discreteL2τNorm_eq_euclidean_smul`,
  `Papers.arxiv_2501_18013.discreteL2τNorm_const`.
- **Explicit finite difference scheme (Eq. (24))**:
  `Papers.arxiv_2501_18013.fhnSchemeV`, `Papers.arxiv_2501_18013.fhnSchemeW`,
  `Papers.arxiv_2501_18013.fhnScheme_step_v`, `Papers.arxiv_2501_18013.fhnScheme_step_w`.
- **Stability identities and repaired Theorem 4(i)–(ii) bounds (Eqs. (26)–(35))**:
  `Papers.arxiv_2501_18013.fhnSchemeV_eq_sum`, `Papers.arxiv_2501_18013.fhnSchemeW_eq_sum`,
  `Papers.arxiv_2501_18013.fhnSchemeV_stability_norm`,
  `Papers.arxiv_2501_18013.fhnSchemeW_stability_norm`.
- **Counterexamples (lines 549, 564–575, 585, and Theorem 4(ii) / Eq. (35))**:
  `Papers.arxiv_2501_18013.fhnScheme_paperLine549_counterexample`,
  `Papers.arxiv_2501_18013.fhnSchemeV_paperEq48_counterexample`,
  `Papers.arxiv_2501_18013.fhnSchemeW_paperEq49_counterexample`,
  `Papers.arxiv_2501_18013.fhnSchemeW_paperThm2ii_counterexample`.

## Source correspondence

- Uniform grid and `L_{2,τ}` norm (Eq. (22), lines 489–501): `gridPoint`,
  `discreteL2τNorm`, `discreteL2τNorm_eq_euclidean_smul`, `discreteL2τNorm_const`.
- Explicit scheme (Eq. (24), lines 515–524): `fhnSchemeV`, `fhnSchemeW`,
  `fhnScheme_step_v`, `fhnScheme_step_w`.
- Theorem 4(i) (Eqs. (26)–(27), lines 533–563): `fhnSchemeV_eq_sum`,
  `fhnSchemeV_stability_norm`, plus counterexamples to Eq. (29)
  (`fhnSchemeV_paperEq48_counterexample`)
  and line 549 (`fhnScheme_paperLine549_counterexample`).
- Theorem 4(ii) (Eqs. (30)–(35), lines 535–536, 577–603): `fhnSchemeW_eq_sum`,
  `fhnSchemeW_stability_norm` (repaired), `fhnSchemeW_paperEq49_counterexample`, and
  `fhnSchemeW_paperThm2ii_counterexample`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2501_18013

/-! ### 1. Uniform Time Grid and `L_{2,τ}` Hilbert-Space Norm -/

section DiscreteSpace

/-- Uniform time grid nodes `t_k = k * τ` on `[0, N * τ]` (`W̄^τ`). -/
@[expose, nolint defsWithUnderscore] def gridPoint (τ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * τ

theorem gridPoint_def (τ : ℝ) (k : ℕ) : gridPoint τ k = (k : ℝ) * τ := rfl

@[simp, grind =]
theorem gridPoint_zero (τ : ℝ) : gridPoint τ 0 = 0 := by
  simp [gridPoint_def]

/-- Discrete `L_{2,τ}` Hilbert-space norm on `EuclideanSpace ℝ (Fin (N + 1))`
(`‖φ^τ‖_{2τ} = (∑_{m=0}^N (φ_m)^2 * τ)^{1/2}`, Eq. (22) in 1D). -/
@[expose, nolint defsWithUnderscore] noncomputable def discreteL2τNorm {N : ℕ} (τ : ℝ)
    (φ : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  Real.sqrt (∑ m : Fin (N + 1), (φ m) ^ 2 * τ)

theorem discreteL2τNorm_def {N : ℕ} (τ : ℝ) (φ : EuclideanSpace ℝ (Fin (N + 1))) :
    discreteL2τNorm τ φ = Real.sqrt (∑ m : Fin (N + 1), (φ m) ^ 2 * τ) := rfl

/-- Exact identification of `discreteL2τNorm τ φ` with the canonical `EuclideanSpace` norm of the
rescaled grid vector `√τ • φ` whenever `τ ≥ 0`. -/
theorem discreteL2τNorm_eq_euclidean_smul {N : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (φ : EuclideanSpace ℝ (Fin (N + 1))) :
    discreteL2τNorm τ φ = ‖Real.sqrt τ • φ‖ := by
  rw [discreteL2τNorm_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : ‖(Real.sqrt τ • φ).ofLp m‖ ^ 2 = (Real.sqrt τ * φ m) ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
    rw [mul_pow, sq_abs, sq_abs]
    ring
  rw [h1, mul_pow, Real.sq_sqrt hτ]
  ring

/-- `discreteL2τNorm τ` evaluated on a spatially constant grid function `m ↦ c` equals
`|c| * √((N + 1) * τ)` whenever `0 ≤ τ`. -/
theorem discreteL2τNorm_const {N : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    discreteL2τNorm τ (WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ c)) =
      |c| * Real.sqrt ((N + 1 : ℝ) * τ) := by
  rw [discreteL2τNorm_def]
  have hsum : (∑ _m : Fin (N + 1), c ^ 2 * τ) = c ^ 2 * ((N + 1 : ℝ) * τ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hnn : 0 ≤ (N + 1 : ℝ) * τ := mul_nonneg (by positivity) hτ
  rw [hsum, Real.sqrt_mul' (c ^ 2) hnn, Real.sqrt_sq_eq_abs]

end DiscreteSpace

/-! ### 2. Explicit Forward-Euler Difference Scheme (Eq. (24)) -/

section DifferenceSchemeDefs

/-- Coupled explicit Euler difference scheme `(v_k, ω_k)` from Eq. (24):
`ω_{k+1} = (1 - γ τ) ω_k + τ v_k` and `v_{k+1} = v_k + (τ / μ)(f(v_k, a) - ω_k + I)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fhnSchemePair (paramA μ γ I τ v₀ ω₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (v₀, ω₀)
  | k + 1 =>
    let p := fhnSchemePair paramA μ γ I τ v₀ ω₀ k
    (p.1 + (τ / μ) * (fhnNonlin paramA p.1 - p.2 + I), (1 - γ * τ) * p.2 + τ * p.1)

/-- Membrane potential iterate `v_k` of Eq. (24). -/
@[expose, nolint defsWithUnderscore]
noncomputable def fhnSchemeV (paramA μ γ I τ v₀ ω₀ : ℝ) (k : ℕ) : ℝ :=
  (fhnSchemePair paramA μ γ I τ v₀ ω₀ k).1

/-- Recovery iterate `ω_k` of Eq. (24). -/
@[expose, nolint defsWithUnderscore]
noncomputable def fhnSchemeW (paramA μ γ I τ v₀ ω₀ : ℝ) (k : ℕ) : ℝ :=
  (fhnSchemePair paramA μ γ I τ v₀ ω₀ k).2

@[simp, grind =]
theorem fhnSchemeV_zero (paramA μ γ I τ v₀ ω₀ : ℝ) :
    fhnSchemeV paramA μ γ I τ v₀ ω₀ 0 = v₀ := rfl

@[simp, grind =]
theorem fhnSchemeW_zero (paramA μ γ I τ v₀ ω₀ : ℝ) :
    fhnSchemeW paramA μ γ I τ v₀ ω₀ 0 = ω₀ := rfl

theorem fhnScheme_step_v (paramA μ γ I τ v₀ ω₀ : ℝ) (k : ℕ) :
    fhnSchemeV paramA μ γ I τ v₀ ω₀ (k + 1) =
      fhnSchemeV paramA μ γ I τ v₀ ω₀ k +
        (τ / μ) *
          (fhnNonlin paramA (fhnSchemeV paramA μ γ I τ v₀ ω₀ k) -
            fhnSchemeW paramA μ γ I τ v₀ ω₀ k + I) := rfl

theorem fhnScheme_step_w (paramA μ γ I τ v₀ ω₀ : ℝ) (k : ℕ) :
    fhnSchemeW paramA μ γ I τ v₀ ω₀ (k + 1) =
      (1 - γ * τ) * fhnSchemeW paramA μ γ I τ v₀ ω₀ k +
        τ * fhnSchemeV paramA μ γ I τ v₀ ω₀ k := rfl

end DifferenceSchemeDefs

/-! ### 3. Closed Summation Forms and Stability Bounds (Theorem 4(i)–(ii)) -/

section StabilityTheorem

/-- Exact telescoping representation (Eq. (26)) for `v_k` with `v_0 = 0`:
`v_k = (τ / μ) * (∑ j ∈ range k, (f(v_j, a) - ω_j) + k * I)`. -/
theorem fhnSchemeV_eq_sum (paramA μ γ I τ ω₀ : ℝ) (k : ℕ) :
    fhnSchemeV paramA μ γ I τ 0 ω₀ k =
      (τ / μ) *
        (∑ j ∈ Finset.range k,
          (fhnNonlin paramA (fhnSchemeV paramA μ γ I τ 0 ω₀ j) -
            fhnSchemeW paramA μ γ I τ 0 ω₀ j) +
          (k : ℝ) * I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fhnScheme_step_v]
    conv_lhs =>
      arg 1
      rw [ih]
    rw [Finset.sum_range_succ, Nat.cast_succ]
    ring

/-- **Theorem 4(i) (Eq. (27), line 534)**: for `0 ≤ τ`, `0 < μ`, and `v_0 = 0` in the explicit
difference scheme Eq. (24), evaluated either in `|·|` or in any spatially constant discrete
`L_{2,τ}` Hilbert-space norm `φ ↦ discreteL2τNorm τ' (WithLp.toLp 2 (fun _ ↦ φ))`,
`|v_k| ≤ (τ / μ) * (∑ j ∈ range k, |f(v_j, a) - ω_j| + k * |I|)`. -/
theorem fhnSchemeV_stability_norm {paramA μ γ I τ ω₀ : ℝ} (hτ : 0 ≤ τ) (hμ : 0 < μ) (k : ℕ) :
    |fhnSchemeV paramA μ γ I τ 0 ω₀ k| ≤
      (τ / μ) *
        (∑ j ∈ Finset.range k,
          |fhnNonlin paramA (fhnSchemeV paramA μ γ I τ 0 ω₀ j) -
            fhnSchemeW paramA μ γ I τ 0 ω₀ j| +
          (k : ℝ) * |I|) := by
  rw [fhnSchemeV_eq_sum, abs_mul, abs_of_nonneg (div_nonneg hτ hμ.le)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hτ hμ.le)
  calc
    |∑ j ∈ Finset.range k,
        (fhnNonlin paramA (fhnSchemeV paramA μ γ I τ 0 ω₀ j) -
          fhnSchemeW paramA μ γ I τ 0 ω₀ j) + (k : ℝ) * I|
      ≤ |∑ j ∈ Finset.range k,
          (fhnNonlin paramA (fhnSchemeV paramA μ γ I τ 0 ω₀ j) -
            fhnSchemeW paramA μ γ I τ 0 ω₀ j)| + |(k : ℝ) * I| := abs_add_le _ _
    _ ≤ ∑ j ∈ Finset.range k,
          |fhnNonlin paramA (fhnSchemeV paramA μ γ I τ 0 ω₀ j) -
            fhnSchemeW paramA μ γ I τ 0 ω₀ j| + (k : ℝ) * |I| := by
        refine add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [abs_mul, Nat.abs_cast]

/-- `L_{2,τ}` Hilbert-space version of Theorem 4(i) for spatially constant grid iterates
`m ↦ c` on `Fin (N + 1)` with weight `0 ≤ τ'`. -/
theorem fhnSchemeV_stability_L2tau {paramA μ γ I τ τ' ω₀ : ℝ} {N : ℕ}
    (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') (hμ : 0 < μ) (k : ℕ) :
    let lift := fun c : ℝ ↦ WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ c)
    discreteL2τNorm τ' (lift (fhnSchemeV paramA μ γ I τ 0 ω₀ k)) ≤
      (τ / μ) *
        (∑ j ∈ Finset.range k,
          discreteL2τNorm τ' (lift (fhnNonlin paramA (fhnSchemeV paramA μ γ I τ 0 ω₀ j) -
            fhnSchemeW paramA μ γ I τ 0 ω₀ j)) +
          (k : ℝ) * discreteL2τNorm τ' (lift I)) := by
  intro lift
  simp only [lift, discreteL2τNorm_const hτ']
  have hsqrt : 0 ≤ Real.sqrt ((N + 1 : ℝ) * τ') := Real.sqrt_nonneg _
  have hsc := mul_le_mul_of_nonneg_right
    (fhnSchemeV_stability_norm (paramA := paramA) (γ := γ) (I := I) (ω₀ := ω₀) hτ hμ k) hsqrt
  refine hsc.trans_eq ?_
  rw [mul_assoc, add_mul, Finset.sum_mul]
  simp only [mul_assoc]

/-- Exact closed-form representation of `ω_k` for Eq. (24) (corrected Eq. (32) restoring
the missing `τ` factor on `v_1` at `k = 2` and retaining `v_0`):
`ω_k = (1 - γ * τ)^k * ω_0 + τ * ∑ j ∈ range k, (1 - γ * τ)^(k - 1 - j) * v_j`. -/
theorem fhnSchemeW_eq_sum (paramA μ γ I τ v₀ ω₀ : ℝ) (k : ℕ) :
    fhnSchemeW paramA μ γ I τ v₀ ω₀ k =
      (1 - γ * τ) ^ k * ω₀ +
        τ * ∑ j ∈ Finset.range k,
          (1 - γ * τ) ^ (k - 1 - j) * fhnSchemeV paramA μ γ I τ v₀ ω₀ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fhnScheme_step_w, ih, Finset.sum_range_succ]
    have hsplit :
        ∑ j ∈ Finset.range k,
          (1 - γ * τ) ^ (k + 1 - 1 - j) * fhnSchemeV paramA μ γ I τ v₀ ω₀ j =
        (1 - γ * τ) * ∑ j ∈ Finset.range k,
          (1 - γ * τ) ^ (k - 1 - j) * fhnSchemeV paramA μ γ I τ v₀ ω₀ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - j = k - 1 - j + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hself : k + 1 - 1 - k = 0 := by omega
    rw [hsplit, hself, pow_zero, one_mul]
    ring

/-- **Theorem 4(ii) (Eq. (35), repaired)**: under the standard explicit step stability bound
`|1 - γ * τ| ≤ 1` and `0 ≤ τ`,
`|ω_k| ≤ |1 - γ * τ|^k * |ω_0| + τ * ∑ j ∈ range k, |v_j| ≤ |ω_0| + τ * ∑ j ∈ range k, |v_j|`.
This repairs lines 535–536 and Eq. (35) (lines 592–601), which omitted the initial-condition
term `|1 - γ * τ|^k * |ω_0|`. -/
theorem fhnSchemeW_stability_norm {paramA μ γ I τ v₀ ω₀ : ℝ}
    (hτ : 0 ≤ τ) (hstep : |1 - γ * τ| ≤ 1) (k : ℕ) :
    |fhnSchemeW paramA μ γ I τ v₀ ω₀ k| ≤
      |1 - γ * τ| ^ k * |ω₀| +
        τ * ∑ j ∈ Finset.range k, |fhnSchemeV paramA μ γ I τ v₀ ω₀ j| ∧
    |fhnSchemeW paramA μ γ I τ v₀ ω₀ k| ≤
      |ω₀| + τ * ∑ j ∈ Finset.range k, |fhnSchemeV paramA μ γ I τ v₀ ω₀ j| := by
  have hpow_le : ∀ m : ℕ, |1 - γ * τ| ^ m ≤ 1 := fun m ↦
    pow_le_one₀ (abs_nonneg _) hstep
  have h1 : |fhnSchemeW paramA μ γ I τ v₀ ω₀ k| ≤
      |1 - γ * τ| ^ k * |ω₀| +
        τ * ∑ j ∈ Finset.range k, |fhnSchemeV paramA μ γ I τ v₀ ω₀ j| := by
    rw [fhnSchemeW_eq_sum]
    calc
      |(1 - γ * τ) ^ k * ω₀ +
          τ * ∑ j ∈ Finset.range k,
            (1 - γ * τ) ^ (k - 1 - j) * fhnSchemeV paramA μ γ I τ v₀ ω₀ j|
        ≤ |(1 - γ * τ) ^ k * ω₀| +
            |τ * ∑ j ∈ Finset.range k,
              (1 - γ * τ) ^ (k - 1 - j) * fhnSchemeV paramA μ γ I τ v₀ ω₀ j| :=
          abs_add_le _ _
      _ = |1 - γ * τ| ^ k * |ω₀| +
            τ * |∑ j ∈ Finset.range k,
              (1 - γ * τ) ^ (k - 1 - j) * fhnSchemeV paramA μ γ I τ v₀ ω₀ j| := by
          rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg hτ]
      _ ≤ |1 - γ * τ| ^ k * |ω₀| +
            τ * ∑ j ∈ Finset.range k,
              |1 - γ * τ| ^ (k - 1 - j) * |fhnSchemeV paramA μ γ I τ v₀ ω₀ j| := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hτ) _
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_pow]
      _ ≤ |1 - γ * τ| ^ k * |ω₀| +
            τ * ∑ j ∈ Finset.range k, |fhnSchemeV paramA μ γ I τ v₀ ω₀ j| := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hτ) _
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_of_le_one_left (abs_nonneg _) (hpow_le (k - 1 - j))
  refine ⟨h1, h1.trans ?_⟩
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (hpow_le k)) _

/-- `L_{2,τ}` Hilbert-space version of the repaired Theorem 4(ii) bound for spatially constant
grid iterates on `Fin (N + 1)` with weight `0 ≤ τ'`. -/
theorem fhnSchemeW_stability_L2tau {paramA μ γ I τ τ' v₀ ω₀ : ℝ} {N : ℕ}
    (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') (hstep : |1 - γ * τ| ≤ 1) (k : ℕ) :
    let lift := fun c : ℝ ↦ WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ c)
    discreteL2τNorm τ' (lift (fhnSchemeW paramA μ γ I τ v₀ ω₀ k)) ≤
      discreteL2τNorm τ' (lift ω₀) +
        τ * ∑ j ∈ Finset.range k,
          discreteL2τNorm τ' (lift (fhnSchemeV paramA μ γ I τ v₀ ω₀ j)) := by
  intro lift
  simp only [lift, discreteL2τNorm_const hτ']
  have hsqrt : 0 ≤ Real.sqrt ((N + 1 : ℝ) * τ') := Real.sqrt_nonneg _
  have hsc := mul_le_mul_of_nonneg_right
    (fhnSchemeW_stability_norm (paramA := paramA) (μ := μ) (γ := γ) (I := I)
      (v₀ := v₀) (ω₀ := ω₀) hτ hstep k).2 hsqrt
  refine hsc.trans_eq ?_
  rw [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]

end StabilityTheorem

/-! ### 4. Source Discrepancy Counterexamples (Section 4) -/

section Errata

/-- Counterexample to line 549 of `fhnbg.tex`, which writes `f_k = v_k(v_k - a)(v_k - 1)` with
reversed sign relative to line 175 (`f(v, a) = v(a - v)(v - 1)`): at `v_k = 1/2` and `a = 0.22`,
line 549 evaluates to `-0.07` whereas `f(1/2, 0.22) = +0.07`. -/
theorem fhnScheme_paperLine549_counterexample :
    let a : ℝ := 22 / 100
    let v : ℝ := 1 / 2
    let paperLine549 : ℝ := v * (v - a) * (v - 1)
    paperLine549 ≠ fhnNonlin a v ∧ paperLine549 = -fhnNonlin a v := by
  intro a v paperLine549
  rw [fhnNonlin_def]
  constructor
  · norm_num [a, v, paperLine549]
  · ring

/-- Counterexample to the literal inequality Eq. (29) (line 573) under the paper's benchmark
parameters `a = 0.22`, `γ = 1.18`, `μ = 0.008` with `(v_0, ω_0) = (0, -0.2)` and `I = 0`, at
`N = 10`, `τ = 1/10`, and `k = 2` (`1 < k < N`, `|1 - γ τ| ≤ 1`): `v_1 = 5/2`, `ω_1 = -441/2500`,
and `|v_2| = 10217/100 = 102.17 > 65/6 = 13 * τ / (15 * μ) + 2 * |I|`. The same strict
violation holds in `discreteL2τNorm τ` on `Fin (N + 1)` since `√((N + 1) * τ) = √(11/10) > 1`. -/
theorem fhnSchemeV_paperEq48_counterexample :
    let a : ℝ := 22 / 100
    let γ : ℝ := 118 / 100
    let μ : ℝ := 8 / 1000
    let I : ℝ := 0
    let N : ℕ := 10
    let τ : ℝ := 1 / (N : ℝ)
    let k : ℕ := 2
    let v2 := fhnSchemeV a μ γ I τ 0 (-1 / 5) k
    (1 < k ∧ k < N ∧ |1 - γ * τ| ≤ 1) ∧
    (13 * τ / (15 * μ) + (k : ℝ) * |I| < |v2|) ∧
    (13 * τ / (15 * μ) + (k : ℝ) *
      discreteL2τNorm τ (WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ I)) <
      discreteL2τNorm τ (WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ v2))) := by
  intro a γ μ I N τ k v2
  have hv1 : fhnSchemeV a μ γ I τ 0 (-1 / 5) 1 = 5 / 2 := by
    rw [fhnScheme_step_v]
    simp only [fhnSchemeV_zero, fhnSchemeW_zero, fhnNonlin_zero]
    norm_num [a, γ, μ, I, N, τ]
  have hw1 : fhnSchemeW a μ γ I τ 0 (-1 / 5) 1 = -441 / 2500 := by
    rw [fhnScheme_step_w]
    simp only [fhnSchemeV_zero, fhnSchemeW_zero]
    norm_num [γ, N, τ]
  have hv2_eq : v2 = -10217 / 100 := by
    dsimp [v2, k]
    rw [fhnScheme_step_v, hv1, hw1, fhnNonlin_def]
    norm_num [a, μ, I, N, τ]
  have h1 : 1 < k ∧ k < N ∧ |1 - γ * τ| ≤ 1 := by
    refine ⟨by norm_num [k], by norm_num [k, N], ?_⟩
    rw [abs_le]
    norm_num [γ, N, τ]
  have h2 : 13 * τ / (15 * μ) + (k : ℝ) * |I| < |v2| := by
    rw [hv2_eq]
    norm_num [μ, I, N, τ, k]
  have h3 :
      13 * τ / (15 * μ) + (k : ℝ) *
        discreteL2τNorm τ (WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ I)) <
      discreteL2τNorm τ (WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ v2)) := by
    rw [discreteL2τNorm_const (by norm_num [τ, N]), discreteL2τNorm_const (by norm_num [τ, N]),
      hv2_eq]
    have hsqrt : (1 : ℝ) < Real.sqrt ((N + 1 : ℝ) * τ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num [N, τ])
    have hI0 : (I : ℝ) = 0 := rfl
    rw [hI0, abs_zero, zero_mul, mul_zero, add_zero]
    have hbound : 13 * τ / (15 * μ) < |(-10217 / 100 : ℝ)| := by
      norm_num [τ, N, μ]
    exact hbound.trans (lt_mul_of_one_lt_right (by norm_num) hsqrt)
  exact ⟨h1, h2, h3⟩

/-- Counterexample to Eq. (32) at `k = 2` (line 585), which omits the step-size factor `τ` on
`v_1` by writing `ω_2 = -(1/5)(1 - γ τ)^2 + v_1` instead of `-(1/5)(1 - γ τ)^2 + τ v_1`:
at the paper's benchmark parameters with `τ = 1/10`, `-(1/5)(1 - γ τ)^2 + v_1` differs from the
actual scheme iterate `ω_2 = -(1/5)(1 - γ τ)^2 + τ v_1`. -/
theorem fhnSchemeW_paperEq49_counterexample :
    let a : ℝ := 22 / 100
    let γ : ℝ := 118 / 100
    let μ : ℝ := 8 / 1000
    let I : ℝ := 0
    let τ : ℝ := 1 / 10
    let v1 := fhnSchemeV a μ γ I τ 0 (-1 / 5) 1
    let w2 := fhnSchemeW a μ γ I τ 0 (-1 / 5) 2
    let paperLine585 := -(1 / 5 : ℝ) * (1 - γ * τ) ^ 2 + v1
    paperLine585 ≠ w2 ∧ paperLine585 - w2 = (1 - τ) * v1 := by
  intro a γ μ I τ v1 w2 paperLine585
  have hw2_eq : w2 = -(1 / 5 : ℝ) * (1 - γ * τ) ^ 2 + τ * v1 := by
    dsimp [w2, v1]
    rw [fhnScheme_step_w, fhnScheme_step_w]
    simp only [fhnSchemeV_zero, fhnSchemeW_zero]
    ring
  have hv1_eq : v1 = 5 / 2 := by
    dsimp [v1]
    rw [fhnScheme_step_v]
    simp only [fhnSchemeV_zero, fhnSchemeW_zero, fhnNonlin_zero]
    norm_num [a, γ, μ, I, τ]
  refine ⟨?_, ?_⟩
  · rw [hw2_eq]
    dsimp [paperLine585]
    rw [hv1_eq]
    norm_num [τ]
  · rw [hw2_eq]
    dsimp [paperLine585]
    ring

/-- Counterexample to the literal Theorem 4(ii) / Eq. (35) bound (lines 535–536, 598–600)
under the paper's benchmark parameters `(a, γ, μ) = (0.22, 1.18, 0.008)` with `(v_0, ω_0) =
(0, -0.2)` and fine step `τ = 0.00025`: at `k = 1`, `ω_1 = (1 - γ τ)(-1/5) = -199941/1000000`,
so `|ω_1| > 0` whereas `τ * ∑_{j ∈ Finset.Ico 1 1}, |v_j| = 0` (and likewise for
`discreteL2τNorm τ`). -/
theorem fhnSchemeW_paperThm2ii_counterexample :
    let a : ℝ := 22 / 100
    let γ : ℝ := 118 / 100
    let μ : ℝ := 8 / 1000
    let I : ℝ := 6 / 10
    let τ : ℝ := 1 / 4000
    let k : ℕ := 1
    let w1 := fhnSchemeW a μ γ I τ 0 (-1 / 5) k
    let N : ℕ := 4000
    |1 - γ * τ| ≤ 1 ∧
    (τ * ∑ j ∈ Finset.Ico 1 k, |fhnSchemeV a μ γ I τ 0 (-1 / 5) j| < |w1|) ∧
    (τ * ∑ j ∈ Finset.Ico 1 k,
      discreteL2τNorm τ (WithLp.toLp 2
        (fun _ : Fin (N + 1) ↦ fhnSchemeV a μ γ I τ 0 (-1 / 5) j)) <
      discreteL2τNorm τ (WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ w1))) := by
  intro a γ μ I τ k w1 N
  have hstep : |1 - γ * τ| ≤ 1 := by
    rw [abs_le]
    norm_num [γ, τ]
  have hw1_eq : w1 = -199941 / 1000000 := by
    dsimp [w1, k]
    rw [fhnScheme_step_w]
    simp only [fhnSchemeV_zero, fhnSchemeW_zero]
    norm_num [γ, τ]
  have hk_empty : Finset.Ico 1 k = ∅ := by simp [k]
  have h1 : τ * ∑ j ∈ Finset.Ico 1 k, |fhnSchemeV a μ γ I τ 0 (-1 / 5) j| < |w1| := by
    rw [hk_empty, Finset.sum_empty, mul_zero, hw1_eq]
    norm_num
  have h2 :
      τ * ∑ j ∈ Finset.Ico 1 k,
        discreteL2τNorm τ (WithLp.toLp 2
          (fun _ : Fin (N + 1) ↦ fhnSchemeV a μ γ I τ 0 (-1 / 5) j)) <
      discreteL2τNorm τ (WithLp.toLp 2 (fun _ : Fin (N + 1) ↦ w1)) := by
    rw [hk_empty, Finset.sum_empty, mul_zero, discreteL2τNorm_const (by norm_num [τ]), hw1_eq]
    have hpos : 0 < Real.sqrt ((N + 1 : ℝ) * τ) :=
      Real.sqrt_pos.mpr (by norm_num [N, τ])
    positivity
  exact ⟨hstep, h1, h2⟩

end Errata

end Papers.arxiv_2501_18013

end
