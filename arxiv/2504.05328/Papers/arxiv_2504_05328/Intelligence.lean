module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, "Watts-Per-Intelligence:
   Part I (Energy Efficiency)", arXiv:2504.05328 (v2), https://arxiv.org/abs/2504.05328.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Basic.Real.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Measuring Intelligence: Legg–Hutter Universal Intelligence and Finite-Task Measures

This module formalizes Section 2 (`Measuring Intelligence`) of Elija Perrier,
*Watts-Per-Intelligence: Part I (Energy Efficiency)* (`arXiv:2504.05328v2`), in Lean with standard
axioms:

- **Legg–Hutter Universal Intelligence**: Using prefix-free Kolmogorov complexity
  `Computability.prefixComplexity : List Bool → ℕ`, we define
  `Papers.arxiv_2504_05328.leggHutterWordIntelligence` over binary word descriptions `List Bool`
  and `Papers.arxiv_2504_05328.leggHutterIntelligence` over any encodable environment class
  `Env` via the binary expansion `Nat.bits (Encodable.encode μ)`. From Kraft's inequality
  (`Computability.summable_two_inv_pow_prefixComplexity` and
  `Computability.tsum_real_two_inv_pow_prefixComplexity_le_one`), we prove summability for all
  uniformly bounded reward functions, nonnegativity, upper bounds under bounded rewards (including
  the unit-interval bound $I_{\mathrm{LH}}(\pi) \le 1$ when $0 \le V_\mu(\pi) \le 1$), and
  monotonicity in the environment reward profile.
- **Finite-Task Intelligence Measure**: For $n$ tasks with difficulty weights $w_i$ and task
  performances $P_i(\pi)$, we define `Papers.arxiv_2504_05328.finiteTaskIntelligence` as
  $\sum_{i=1}^n w_i P_i(\pi)$, establishing base/inductive evaluation lemmas, constant-performance
  identities, nonnegativity, upper bounds by total task weight $\sum_i w_i$, and monotonicity in
  both task performances and task weights.
- **Composite Agent–Substrate Systems**: Modeling a composite intelligent system
  $\Sigma = (\mathcal{A}, \mathcal{H})$ directly on the canonical product `Alg × Sub`, we define
  `Papers.arxiv_2504_05328.compositeTaskIntelligence`, prove substrate-dominance monotonicity
  for a fixed algorithm `A`, and instantiate the framework on a concrete two-task benchmark
  (`Papers.arxiv_2504_05328.example_two_task_intelligence`).

## Main declarations

- `Papers.arxiv_2504_05328.leggHutterWordIntelligence`,
  `Papers.arxiv_2504_05328.leggHutterIntelligence`: Legg–Hutter universal intelligence over
  binary words and encodable environment families.
- `Papers.arxiv_2504_05328.summable_leggHutterWordTerm`,
  `Papers.arxiv_2504_05328.summable_leggHutterTerm`,
  `Papers.arxiv_2504_05328.leggHutterWordIntelligence_nonneg`,
  `Papers.arxiv_2504_05328.leggHutterIntelligence_nonneg`,
  `Papers.arxiv_2504_05328.leggHutterWordIntelligence_le_of_le`,
  `Papers.arxiv_2504_05328.leggHutterIntelligence_le_of_le`,
  `Papers.arxiv_2504_05328.leggHutterWordIntelligence_le_one`,
  `Papers.arxiv_2504_05328.leggHutterIntelligence_le_one`,
  `Papers.arxiv_2504_05328.leggHutterWordIntelligence_mono`,
  `Papers.arxiv_2504_05328.leggHutterIntelligence_mono`: summability, normalization bounds, and
  monotonicity for Legg–Hutter universal intelligence.
- `Papers.arxiv_2504_05328.finiteTaskIntelligence`,
  `Papers.arxiv_2504_05328.finiteTaskIntelligence_nonneg`,
  `Papers.arxiv_2504_05328.finiteTaskIntelligence_le_sum_weights`,
  `Papers.arxiv_2504_05328.finiteTaskIntelligence_mono_perf`,
  `Papers.arxiv_2504_05328.finiteTaskIntelligence_mono_weight`: finite-task intelligence measure
  and its basic structural properties.
- `Papers.arxiv_2504_05328.compositeTaskIntelligence`,
  `Papers.arxiv_2504_05328.compositeTaskIntelligence_le_of_perf_le`,
  `Papers.arxiv_2504_05328.example_two_task_intelligence`: composite agent–substrate intelligence
  $I(\mathcal{A}, \mathcal{H})$, substrate comparison, and concrete two-task witness.

## Source correspondence

Corresponds to `main.tex`, Section 2:
- Eq. (1): `Papers.arxiv_2504_05328.leggHutterWordIntelligence`,
  `Papers.arxiv_2504_05328.leggHutterIntelligence`, and their summability, nonnegativity,
  upper-bound, and monotonicity theorems.
- Eq. (2): `Papers.arxiv_2504_05328.finiteTaskIntelligence` and its
  evaluation, nonnegativity, weight-sum bound, and monotonicity lemmas.
- Composite system $\Sigma = (\mathcal{A}, \mathcal{H})$ (Section 2, p. 3):
  `Papers.arxiv_2504_05328.compositeTaskIntelligence`,
  `Papers.arxiv_2504_05328.compositeTaskIntelligence_le_of_perf_le`, and
  `Papers.arxiv_2504_05328.example_two_task_intelligence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_05328

section LeggHutter

private lemma bits_injective : Function.Injective Nat.bits :=
  fun m n h ↦ by rw [← Computability.ofBits_bits m, ← Computability.ofBits_bits n, h]

private lemma encode_bits_injective (Env : Type*) [Encodable Env] :
    Function.Injective (fun μ : Env ↦ Nat.bits (Encodable.encode μ)) :=
  bits_injective.comp Encodable.encode_injective

private lemma tsum_two_inv_pow_prefixComplexity_encode_bits_le_one
    (Env : Type*) [Encodable Env] :
    (∑' μ : Env,
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ))) ≤ 1 := by
  have hsum : Summable (fun μ : Env ↦
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ))) :=
    Computability.summable_two_inv_pow_prefixComplexity.comp_injective
      (encode_bits_injective Env)
  exact (hsum.tsum_le_tsum_of_inj
    (g := fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x)
    (fun μ : Env ↦ Nat.bits (Encodable.encode μ)) (encode_bits_injective Env)
    (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr zero_le_two) _)
    (fun _ ↦ le_rfl)
    Computability.summable_two_inv_pow_prefixComplexity).trans
    Computability.tsum_real_two_inv_pow_prefixComplexity_le_one

/-- Legg–Hutter universal intelligence $I_{\mathrm{LH}}(V) = \sum_{x \in \{0,1\}^*} 2^{-K(x)} V(x)$
evaluated directly over binary word descriptions `x : List Bool` weighted by
`Computability.prefixComplexity`. -/
noncomputable def leggHutterWordIntelligence (V : List Bool → ℝ) : ℝ :=
  ∑' x : List Bool, (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * V x

/-- Definitional unfolding of `leggHutterWordIntelligence`. -/
lemma leggHutterWordIntelligence_def (V : List Bool → ℝ) :
    leggHutterWordIntelligence V =
      ∑' x : List Bool, (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * V x := rfl

/-- Legg–Hutter universal intelligence $I_{\mathrm{LH}}(V) = \sum_{\mu \in \mathcal{M}} 2^{-K(\mu)}
V(\mu)$ over an encodable environment family `Env`, encoding each environment `μ` via the binary
expansion `Nat.bits (Encodable.encode μ)` of its `Encodable` code. -/
noncomputable def leggHutterIntelligence {Env : Type*} [Encodable Env] (V : Env → ℝ) : ℝ :=
  ∑' μ : Env,
    (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * V μ

/-- Definitional unfolding of `leggHutterIntelligence`. -/
lemma leggHutterIntelligence_def {Env : Type*} [Encodable Env] (V : Env → ℝ) :
    leggHutterIntelligence V =
      ∑' μ : Env,
        (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * V μ := rfl

/-- Zero reward yields zero Legg–Hutter binary-word intelligence. -/
@[simp, grind =]
lemma leggHutterWordIntelligence_zero :
    leggHutterWordIntelligence (fun _ ↦ 0) = 0 := by
  simp [leggHutterWordIntelligence]

/-- Zero reward yields zero Legg–Hutter intelligence on any encodable environment class. -/
@[simp, grind =]
lemma leggHutterIntelligence_zero {Env : Type*} [Encodable Env] :
    leggHutterIntelligence (fun _ : Env ↦ 0) = 0 := by
  simp [leggHutterIntelligence]

/-- For any uniformly bounded reward function `V : List Bool → ℝ`, the Legg–Hutter binary-word
series `x ↦ (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * V x` is summable in `ℝ`. -/
theorem summable_leggHutterWordTerm {V : List Bool → ℝ}
    (hV : ∃ M : ℝ, ∀ x : List Bool, |V x| ≤ M) :
    Summable (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * V x) := by
  obtain ⟨M, hM⟩ := hV
  refine (Computability.summable_two_inv_pow_prefixComplexity.mul_right M).of_norm_bounded
    fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr zero_le_two) _)]
  exact mul_le_mul_of_nonneg_left (hM x) (pow_nonneg (inv_nonneg.mpr zero_le_two) _)

/-- For any encodable environment type `Env` and uniformly bounded reward function `V : Env → ℝ`,
the Legg–Hutter series
`μ ↦ (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * V μ` is
summable in `ℝ`. -/
theorem summable_leggHutterTerm {Env : Type*} [Encodable Env] {V : Env → ℝ}
    (hV : ∃ M : ℝ, ∀ μ : Env, |V μ| ≤ M) :
    Summable (fun μ : Env ↦
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * V μ) := by
  obtain ⟨M, hM⟩ := hV
  have hdom : Summable (fun μ : Env ↦
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * M) :=
    (Computability.summable_two_inv_pow_prefixComplexity.mul_right M).comp_injective
      (encode_bits_injective Env)
  refine hdom.of_norm_bounded fun μ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr zero_le_two) _)]
  exact mul_le_mul_of_nonneg_left (hM μ) (pow_nonneg (inv_nonneg.mpr zero_le_two) _)

/-- Legg–Hutter binary-word intelligence is nonnegative whenever the reward function `V` is
pointwise nonnegative. -/
theorem leggHutterWordIntelligence_nonneg {V : List Bool → ℝ}
    (hV : ∀ x : List Bool, 0 ≤ V x) : 0 ≤ leggHutterWordIntelligence V :=
  tsum_nonneg fun x ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr zero_le_two) _) (hV x)

/-- Legg–Hutter universal intelligence is nonnegative whenever the environment reward function `V`
is pointwise nonnegative. -/
theorem leggHutterIntelligence_nonneg {Env : Type*} [Encodable Env] {V : Env → ℝ}
    (hV : ∀ μ : Env, 0 ≤ V μ) : 0 ≤ leggHutterIntelligence V :=
  tsum_nonneg fun μ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr zero_le_two) _) (hV μ)

/-- If `0 ≤ V x ≤ M` for all binary words `x` with `0 ≤ M`, then
`leggHutterWordIntelligence V ≤ M` by Kraft's inequality. -/
theorem leggHutterWordIntelligence_le_of_le {V : List Bool → ℝ} {M : ℝ}
    (h0 : ∀ x : List Bool, 0 ≤ V x) (hM : ∀ x : List Bool, V x ≤ M) (hM0 : 0 ≤ M) :
    leggHutterWordIntelligence V ≤ M := by
  have hsumV : Summable (fun x : List Bool ↦
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * V x) :=
    summable_leggHutterWordTerm ⟨M, fun x ↦ by rw [abs_of_nonneg (h0 x)]; exact hM x⟩
  have hsumM : Summable (fun x : List Bool ↦
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * M) :=
    Computability.summable_two_inv_pow_prefixComplexity.mul_right M
  calc leggHutterWordIntelligence V
      ≤ ∑' x : List Bool, (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * M :=
        hsumV.tsum_le_tsum
          (fun x ↦ mul_le_mul_of_nonneg_left (hM x) (pow_nonneg (inv_nonneg.mpr zero_le_two) _))
          hsumM
    _ = (∑' x : List Bool, (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x) * M :=
        tsum_mul_right
    _ ≤ 1 * M :=
        mul_le_mul_of_nonneg_right Computability.tsum_real_two_inv_pow_prefixComplexity_le_one hM0
    _ = M := one_mul M

/-- If `0 ≤ V μ ≤ M` for all environments `μ : Env` with `0 ≤ M`, then
`leggHutterIntelligence V ≤ M` by Kraft's inequality. -/
theorem leggHutterIntelligence_le_of_le {Env : Type*} [Encodable Env] {V : Env → ℝ} {M : ℝ}
    (h0 : ∀ μ : Env, 0 ≤ V μ) (hM : ∀ μ : Env, V μ ≤ M) (hM0 : 0 ≤ M) :
    leggHutterIntelligence V ≤ M := by
  have hsumV : Summable (fun μ : Env ↦
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * V μ) :=
    summable_leggHutterTerm ⟨M, fun μ ↦ by rw [abs_of_nonneg (h0 μ)]; exact hM μ⟩
  have hsumM : Summable (fun μ : Env ↦
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * M) :=
    (Computability.summable_two_inv_pow_prefixComplexity.mul_right M).comp_injective
      (encode_bits_injective Env)
  calc leggHutterIntelligence V
      ≤ ∑' μ : Env,
          (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ)) * M :=
        hsumV.tsum_le_tsum
          (fun μ ↦ mul_le_mul_of_nonneg_left (hM μ) (pow_nonneg (inv_nonneg.mpr zero_le_two) _))
          hsumM
    _ = (∑' μ : Env,
          (2 : ℝ)⁻¹ ^ Computability.prefixComplexity (Nat.bits (Encodable.encode μ))) * M :=
        tsum_mul_right
    _ ≤ 1 * M :=
        mul_le_mul_of_nonneg_right (tsum_two_inv_pow_prefixComplexity_encode_bits_le_one Env) hM0
    _ = M := one_mul M

/-- Normalized rewards `0 ≤ V x ≤ 1` yield `leggHutterWordIntelligence V ≤ 1`. -/
theorem leggHutterWordIntelligence_le_one {V : List Bool → ℝ}
    (h0 : ∀ x : List Bool, 0 ≤ V x) (h1 : ∀ x : List Bool, V x ≤ 1) :
    leggHutterWordIntelligence V ≤ 1 :=
  leggHutterWordIntelligence_le_of_le h0 h1 zero_le_one

/-- Normalized rewards `0 ≤ V μ ≤ 1` yield `leggHutterIntelligence V ≤ 1`. -/
theorem leggHutterIntelligence_le_one {Env : Type*} [Encodable Env] {V : Env → ℝ}
    (h0 : ∀ μ : Env, 0 ≤ V μ) (h1 : ∀ μ : Env, V μ ≤ 1) :
    leggHutterIntelligence V ≤ 1 :=
  leggHutterIntelligence_le_of_le h0 h1 zero_le_one

/-- Monotonicity of Legg–Hutter binary-word intelligence for bounded reward functions:
if `V₁ x ≤ V₂ x` pointwise and both `V₁` and `V₂` are uniformly bounded, then
`leggHutterWordIntelligence V₁ ≤ leggHutterWordIntelligence V₂`. -/
theorem leggHutterWordIntelligence_mono {V₁ V₂ : List Bool → ℝ}
    (hV₁ : ∃ M₁ : ℝ, ∀ x : List Bool, |V₁ x| ≤ M₁)
    (hV₂ : ∃ M₂ : ℝ, ∀ x : List Bool, |V₂ x| ≤ M₂)
    (hle : ∀ x : List Bool, V₁ x ≤ V₂ x) :
    leggHutterWordIntelligence V₁ ≤ leggHutterWordIntelligence V₂ :=
  (summable_leggHutterWordTerm hV₁).tsum_le_tsum
    (fun x ↦ mul_le_mul_of_nonneg_left (hle x) (pow_nonneg (inv_nonneg.mpr zero_le_two) _))
    (summable_leggHutterWordTerm hV₂)

/-- Monotonicity of Legg–Hutter universal intelligence for bounded reward functions:
if `V₁ μ ≤ V₂ μ` pointwise and both `V₁` and `V₂` are uniformly bounded, then
`leggHutterIntelligence V₁ ≤ leggHutterIntelligence V₂`. -/
theorem leggHutterIntelligence_mono {Env : Type*} [Encodable Env] {V₁ V₂ : Env → ℝ}
    (hV₁ : ∃ M₁ : ℝ, ∀ μ : Env, |V₁ μ| ≤ M₁)
    (hV₂ : ∃ M₂ : ℝ, ∀ μ : Env, |V₂ μ| ≤ M₂)
    (hle : ∀ μ : Env, V₁ μ ≤ V₂ μ) :
    leggHutterIntelligence V₁ ≤ leggHutterIntelligence V₂ :=
  (summable_leggHutterTerm hV₁).tsum_le_tsum
    (fun μ ↦ mul_le_mul_of_nonneg_left (hle μ) (pow_nonneg (inv_nonneg.mpr zero_le_two) _))
    (summable_leggHutterTerm hV₂)

/-- Non-vacuity witness for `leggHutterWordIntelligence`: the indicator of the empty word `[]`
has strictly positive universal intelligence at most `1`. -/
theorem exists_leggHutterWordIntelligence_pos :
    ∃ V : List Bool → ℝ, (∀ x : List Bool, 0 ≤ V x ∧ V x ≤ 1) ∧
      0 < leggHutterWordIntelligence V ∧ leggHutterWordIntelligence V ≤ 1 := by
  let V : List Bool → ℝ := fun x ↦ if x = [] then 1 else 0
  have hbnd : ∀ x : List Bool, 0 ≤ V x ∧ V x ≤ 1 := fun x ↦ by
    dsimp only [V]; split_ifs <;> norm_num
  have heval : leggHutterWordIntelligence V =
      (2 : ℝ)⁻¹ ^ Computability.prefixComplexity [] := by
    rw [leggHutterWordIntelligence_def]
    have hterm : (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ Computability.prefixComplexity x * V x) =
        fun x : List Bool ↦
          if x = [] then (2 : ℝ)⁻¹ ^ Computability.prefixComplexity [] else 0 := by
      ext x; dsimp only [V]; split_ifs with hx <;> simp [hx]
    rw [hterm, tsum_ite_eq]
  refine ⟨V, hbnd, ?_, leggHutterWordIntelligence_le_one (fun x ↦ (hbnd x).1)
    (fun x ↦ (hbnd x).2)⟩
  rw [heval]
  positivity

end LeggHutter

section FiniteTask

/-- Finite-task intelligence measure $I(\pi) = \sum_{i=1}^n w_i P_i(\pi)$ aggregating task
performances `P : Fin n → ℝ` weighted by difficulty weights `w : Fin n → ℝ`. -/
def finiteTaskIntelligence {n : ℕ} (w P : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * P i

/-- Definitional unfolding of `finiteTaskIntelligence`. -/
lemma finiteTaskIntelligence_def {n : ℕ} (w P : Fin n → ℝ) :
    finiteTaskIntelligence w P = ∑ i : Fin n, w i * P i := rfl

/-- Over an empty task family (`n = 0`), `finiteTaskIntelligence` vanishes. -/
@[simp, grind =]
lemma finiteTaskIntelligence_zero (w P : Fin 0 → ℝ) :
    finiteTaskIntelligence w P = 0 := by
  simp [finiteTaskIntelligence]

/-- Inductive decomposition of `finiteTaskIntelligence` on `Fin (n + 1)` into the head task `0`
and the tail tasks `Fin.succ`. -/
@[simp, grind =]
lemma finiteTaskIntelligence_succ {n : ℕ} (w P : Fin (n + 1) → ℝ) :
    finiteTaskIntelligence w P =
      w 0 * P 0 + finiteTaskIntelligence (fun i ↦ w i.succ) (fun i ↦ P i.succ) := by
  simp [finiteTaskIntelligence, Fin.sum_univ_succ]

/-- Complete task failure (`P = fun _ ↦ 0`) yields zero `finiteTaskIntelligence`. -/
@[simp, grind =]
lemma finiteTaskIntelligence_const_zero {n : ℕ} (w : Fin n → ℝ) :
    finiteTaskIntelligence w (fun _ ↦ 0) = 0 := by
  simp [finiteTaskIntelligence]

/-- Complete satisfaction of all tasks (`P = fun _ ↦ 1`) yields the total task weight
`∑ i : Fin n, w i`. -/
@[simp, grind =]
lemma finiteTaskIntelligence_const_one {n : ℕ} (w : Fin n → ℝ) :
    finiteTaskIntelligence w (fun _ ↦ 1) = ∑ i : Fin n, w i := by
  simp [finiteTaskIntelligence]

/-- `finiteTaskIntelligence` is nonnegative when all task weights `w i` and task performances
`P i` are nonnegative. -/
theorem finiteTaskIntelligence_nonneg {n : ℕ} {w P : Fin n → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hP : ∀ i : Fin n, 0 ≤ P i) :
    0 ≤ finiteTaskIntelligence w P :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hP i)

/-- When all task weights are nonnegative (`0 ≤ w i`) and task performances satisfy `P i ≤ 1`,
`finiteTaskIntelligence w P` is bounded above by the total difficulty weight `∑ i, w i`. -/
theorem finiteTaskIntelligence_le_sum_weights {n : ℕ} {w P : Fin n → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hP : ∀ i : Fin n, P i ≤ 1) :
    finiteTaskIntelligence w P ≤ ∑ i : Fin n, w i :=
  Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw i) (hP i)

/-- `finiteTaskIntelligence` is monotone in task performance when task weights are nonnegative. -/
theorem finiteTaskIntelligence_mono_perf {n : ℕ} {w P₁ P₂ : Fin n → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hP : ∀ i : Fin n, P₁ i ≤ P₂ i) :
    finiteTaskIntelligence w P₁ ≤ finiteTaskIntelligence w P₂ :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hP i) (hw i)

/-- `finiteTaskIntelligence` is monotone in task difficulty weights when task performances are
nonnegative. -/
theorem finiteTaskIntelligence_mono_weight {n : ℕ} {w₁ w₂ P : Fin n → ℝ}
    (hw : ∀ i : Fin n, w₁ i ≤ w₂ i) (hP : ∀ i : Fin n, 0 ≤ P i) :
    finiteTaskIntelligence w₁ P ≤ finiteTaskIntelligence w₂ P :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (hP i)

end FiniteTask

section CompositeSystem

/-- Finite-task intelligence $I(\Sigma)$ of an agent–substrate composite system
$\Sigma = (\mathcal{A}, \mathcal{H}) \in \mathrm{Alg} \times \mathrm{Sub}$, evaluated via
`finiteTaskIntelligence` at the composite system's task performance profile `perf σ`. -/
def compositeTaskIntelligence {Alg Sub : Type*} {n : ℕ}
    (w : Fin n → ℝ) (perf : Alg × Sub → Fin n → ℝ) (σ : Alg × Sub) : ℝ :=
  finiteTaskIntelligence w (perf σ)

/-- Definitional unfolding of `compositeTaskIntelligence`. -/
lemma compositeTaskIntelligence_def {Alg Sub : Type*} {n : ℕ}
    (w : Fin n → ℝ) (perf : Alg × Sub → Fin n → ℝ) (σ : Alg × Sub) :
    compositeTaskIntelligence w perf σ = finiteTaskIntelligence w (perf σ) := rfl

/-- `simp` and `grind` unfolding of `compositeTaskIntelligence` to `finiteTaskIntelligence`. -/
@[simp, grind =]
lemma compositeTaskIntelligence_apply {Alg Sub : Type*} {n : ℕ}
    (w : Fin n → ℝ) (perf : Alg × Sub → Fin n → ℝ) (σ : Alg × Sub) :
    compositeTaskIntelligence w perf σ = finiteTaskIntelligence w (perf σ) := rfl

/-- `compositeTaskIntelligence` is nonnegative when task weights and composite performances are
nonnegative. -/
theorem compositeTaskIntelligence_nonneg {Alg Sub : Type*} {n : ℕ}
    {w : Fin n → ℝ} {perf : Alg × Sub → Fin n → ℝ} {σ : Alg × Sub}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hperf : ∀ i : Fin n, 0 ≤ perf σ i) :
    0 ≤ compositeTaskIntelligence w perf σ :=
  finiteTaskIntelligence_nonneg hw hperf

/-- When task weights are nonnegative and composite task performances are at most `1`,
`compositeTaskIntelligence w perf σ` is bounded above by `∑ i, w i`. -/
theorem compositeTaskIntelligence_le_sum_weights {Alg Sub : Type*} {n : ℕ}
    {w : Fin n → ℝ} {perf : Alg × Sub → Fin n → ℝ} {σ : Alg × Sub}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hperf : ∀ i : Fin n, perf σ i ≤ 1) :
    compositeTaskIntelligence w perf σ ≤ ∑ i : Fin n, w i :=
  finiteTaskIntelligence_le_sum_weights hw hperf

/-- Substrate comparison for a fixed algorithm `A`: if substrate `H₁` achieves at most the task
performance of substrate `H₂` on algorithm `A` across all tasks (`perf (A, H₁) i ≤ perf (A, H₂) i`)
and task weights are nonnegative, then
`compositeTaskIntelligence w perf (A, H₁) ≤ compositeTaskIntelligence w perf (A, H₂)`. -/
theorem compositeTaskIntelligence_le_of_perf_le {Alg Sub : Type*} {n : ℕ}
    {w : Fin n → ℝ} {perf : Alg × Sub → Fin n → ℝ} {A : Alg} {H₁ H₂ : Sub}
    (hw : ∀ i : Fin n, 0 ≤ w i)
    (hperf : ∀ i : Fin n, perf (A, H₁) i ≤ perf (A, H₂) i) :
    compositeTaskIntelligence w perf (A, H₁) ≤ compositeTaskIntelligence w perf (A, H₂) :=
  finiteTaskIntelligence_mono_perf hw hperf

/-- Concrete two-task non-vacuity witness on `Fin 2` comparing an algorithm `()` across two
substrates (`false` and `true`) with positive task difficulty weights `1 / 2` and `3 / 2` and
normalized task performances in `[0, 1]`. -/
theorem example_two_task_intelligence :
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 3 / 2
    let perf : Unit × Bool → Fin 2 → ℝ := fun σ i ↦
      if σ.2 then (if i = 0 then 1 else 4 / 5) else (if i = 0 then 4 / 5 else 2 / 5)
    (∀ i : Fin 2, 0 < w i) ∧
      (∀ σ : Unit × Bool, ∀ i : Fin 2, 0 ≤ perf σ i ∧ perf σ i ≤ 1) ∧
      compositeTaskIntelligence w perf ((), false) = 1 ∧
      compositeTaskIntelligence w perf ((), true) = 17 / 10 ∧
      compositeTaskIntelligence w perf ((), false) <
        compositeTaskIntelligence w perf ((), true) := by
  intro w perf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [w]
  · intro σ i
    rcases σ with ⟨⟨⟩, b⟩
    cases b <;> fin_cases i <;> simp [perf] <;> norm_num
  · simp [compositeTaskIntelligence, finiteTaskIntelligence, Fin.sum_univ_two, w, perf]
    norm_num
  · simp [compositeTaskIntelligence, finiteTaskIntelligence, Fin.sum_univ_two, w, perf]
    norm_num
  · simp [compositeTaskIntelligence, finiteTaskIntelligence, Fin.sum_univ_two, w, perf]
    norm_num

end CompositeSystem

end Papers.arxiv_2504_05328

end
