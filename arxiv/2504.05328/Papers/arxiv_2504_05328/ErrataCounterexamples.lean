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

public import Papers.arxiv_2504_05328.Intelligence
public import Papers.arxiv_2504_05328.WattsPerIntelligence
public import Papers.arxiv_2504_05328.AlgorithmicThermodynamics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Formalization Notes Counterexamples for Algorithmic Efficiency Bounds

Formalization under standard Lean axioms of explicit counterexamples on genuine carriers for
three mathematical discrepancies in Section 4 of Elija Perrier,
*Watts-Per-Intelligence: Part I (Energy Efficiency)* (`arXiv:2504.05328v2`):

- **Normalized Geometric Binary-Word Distribution and Environmental Entropy-Flow Sign**: Defines
  the strictly positive normalized probability mass function
  `Papers.arxiv_2504_05328.geometricWordPMF` ($\pi(w) = 3^{-(|w| + 1)}$ on `List Bool`), proves
  summability and unit total mass $\sum_{w \in \{0,1\}^*} \pi(w) = 1$, and establishes
  `Papers.arxiv_2504_05328.erratum_env_entropy_flow_sign` showing that on $x = []$ and
  $y = [\mathrm{true}]$ the coarse-grained algorithmic entropy increment $S_\pi(y) - S_\pi(x)$
  differs from $(K(y) - K(x)) + (\log_2 \pi(x) - \log_2 \pi(y))$.
- **Sign of $-\log(1 / \delta)$**: Establishes
  `Papers.arxiv_2504_05328.erratum_neg_log_inv_delta_sign`, proving $-\log_2(1/\delta) < 0$ and
  $-\ln(1/\delta) < 0$ for every probability threshold $0 < \delta < 1$.
- **Unconditional High-Complexity States and Negativity of Printed Extended Bounds**: Proves
  `Papers.arxiv_2504_05328.exists_prefixComplexityCond_ge` (unconditional existence of binary
  words $x$ with arbitrarily large conditional prefix-free Kolmogorov complexity $K(x \mid y)$)
  and constructs explicit active one-task thermodynamic configurations witnessing
  `Papers.arxiv_2504_05328.erratum_extended_alg_bound_counterexample`,
  `Papers.arxiv_2504_05328.erratum_adaptivity_bound_counterexample`, and
  `Papers.arxiv_2504_05328.erratum_extended_bounds_counterexample`.

## Main declarations

- `Papers.arxiv_2504_05328.geometricWordPMF`,
  `Papers.arxiv_2504_05328.geometricWordPMF_def`,
  `Papers.arxiv_2504_05328.geometricWordPMF_pos`,
  `Papers.arxiv_2504_05328.summable_geometricWordPMF`,
  `Papers.arxiv_2504_05328.tsum_geometricWordPMF`: strictly positive normalized probability
  distribution $\pi(w) = 3^{-(|w| + 1)}$ over finite binary words `List Bool`.
- `Papers.arxiv_2504_05328.erratum_env_entropy_flow_sign`: counterexample to the reversed sign
  on the environmental entropy-flow term in the coarse-grained algorithmic entropy decomposition.
- `Papers.arxiv_2504_05328.erratum_neg_log_inv_delta_sign`: strict negativity of
  $-\log_2(1/\delta)$ and $-\ln(1/\delta)$ for $0 < \delta < 1$.
- `Papers.arxiv_2504_05328.exists_prefixComplexityCond_ge`: existence of binary words with
  arbitrarily large conditional prefix-free Kolmogorov complexity $K(x \mid y)$.
- `Papers.arxiv_2504_05328.erratum_extended_alg_bound_counterexample`,
  `Papers.arxiv_2504_05328.erratum_adaptivity_bound_counterexample`,
  `Papers.arxiv_2504_05328.erratum_extended_bounds_counterexample`: counterexamples to the
  printed extended algorithmic efficiency and structural adaptivity efficiency inequalities on an
  active one-task intelligent system.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.05328v2`), Section 4:
- Unnumbered entropy-change decomposition following Eq. (12) (`\label{eqn:entropycoarse}`, lines
  213–220): `Papers.arxiv_2504_05328.geometricWordPMF`,
  `Papers.arxiv_2504_05328.tsum_geometricWordPMF`,
  `Papers.arxiv_2504_05328.erratum_env_entropy_flow_sign`.
- Proof of Theorem 2 (`\label{thm:AlgBoundExtended}`, line 303):
  `Papers.arxiv_2504_05328.erratum_neg_log_inv_delta_sign`.
- Theorem 2 (`\label{thm:AlgBoundExtended}`, Eq. 14, lines
  241–254) and Theorem 3 (`\label{thm:AdaptExtended}`, Eq. 16,
  lines 338–351): `Papers.arxiv_2504_05328.exists_prefixComplexityCond_ge`,
  `Papers.arxiv_2504_05328.erratum_extended_alg_bound_counterexample`,
  `Papers.arxiv_2504_05328.erratum_adaptivity_bound_counterexample`,
  `Papers.arxiv_2504_05328.erratum_extended_bounds_counterexample`.

## Formalization Notes

In `main.tex` (`arXiv:2504.05328v2`, Section 4):
1. In the unnumbered decomposition following `\label{eqn:entropycoarse}` (lines 213–220),
   $S_\pi(y) - S_\pi(x)$ is expanded as $(K(y) - K(x)) + [\log_2 \pi(x) - \log_2 \pi(y)]$, which
   has the opposite sign on the coarse-grained measure term; the exact identity is
   $(K(y) - K(x)) - [\log_2 \pi(x) - \log_2 \pi(y)] =
   (K(y) - K(x)) + [\log_2 \pi(y) - \log_2 \pi(x)]$
   (`Papers.arxiv_2504_05328.algorithmicEntropy_sub_eq` in `AlgorithmicThermodynamics.lean`).
2. In the proof of `\label{thm:AlgBoundExtended}` (line 303), the parenthetical statement
   $-\log(1/\delta) > 0$ reverses the sign of $\log(1/\delta)$ for $0 < \delta < 1$.
3. In `\label{thm:AlgBoundExtended}` (`\label{eq:NovelAlgBoundExtended}`, Eq. 14) and
   `\label{thm:AdaptExtended}` (`\label{eq:NovelAdaptExtended}`, Eq. 16), for a deterministic
   transition $x \mapsto []$ of probability $p = 1$, threshold $\delta = 1/2$, duration $\tau = 1$,
   and a high-complexity initial state $x$ ($K(x \mid []) \ge 2$), the printed right-hand sides
   are at most $-1 < 0$ in both base-$2$ and natural logarithms, whereas $I / P > 0$ and
   $\Delta I / \Delta E > 0$ on active systems; the repaired bounds are established in
   `Papers.arxiv_2504_05328.AlgorithmicThermodynamics`.
-/

@[expose] public section

namespace Papers.arxiv_2504_05328

open scoped ENNReal NNReal

section EntropyFlowSign

/-- Normalized positive geometric probability mass function $\pi(w) = 3^{-(|w| + 1)}$ over finite
binary words `w : List Bool`. -/
noncomputable def geometricWordPMF (w : List Bool) : ℝ :=
  (3 : ℝ)⁻¹ ^ (w.length + 1)

/-- Definitional unfolding of `geometricWordPMF`. -/
lemma geometricWordPMF_def (w : List Bool) :
    geometricWordPMF w = (3 : ℝ)⁻¹ ^ (w.length + 1) := rfl

/-- Every finite binary word `w` receives strictly positive probability under
`geometricWordPMF`. -/
theorem geometricWordPMF_pos (w : List Bool) : 0 < geometricWordPMF w := by
  rw [geometricWordPMF_def]
  positivity

private lemma tsum_ennreal_geometricWordPMF :
    (∑' w : List Bool, (3 : ℝ≥0∞)⁻¹ ^ (w.length + 1)) = 1 := by
  rw [← (Equiv.sigmaFiberEquiv List.length).tsum_eq
    (fun w : List Bool ↦ (3 : ℝ≥0∞)⁻¹ ^ (w.length + 1)), tsum_sigma']
  have hlevel : ∀ n : ℕ,
      (∑' w : {w : List Bool // w.length = n}, (3 : ℝ≥0∞)⁻¹ ^ (w.1.length + 1)) =
        (3 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹) ^ n := by
    intro n
    let e : {w : List Bool // w.length = n} ≃
        {w : List Bool // w ∈ Computability.stringsOfLength n} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ Computability.mem_stringsOfLength.symm
    have he :
        (∑' w : {w : List Bool // w.length = n}, (3 : ℝ≥0∞)⁻¹ ^ (w.1.length + 1)) =
          ∑' w : {w : List Bool // w ∈ Computability.stringsOfLength n},
            (3 : ℝ≥0∞)⁻¹ ^ (w.1.length + 1) :=
      e.tsum_eq (fun w : {w : List Bool // w ∈ Computability.stringsOfLength n} ↦
        (3 : ℝ≥0∞)⁻¹ ^ (w.1.length + 1))
    rw [he, tsum_fintype,
      Finset.sum_coe_sort (Computability.stringsOfLength n)
        (fun w : List Bool ↦ (3 : ℝ≥0∞)⁻¹ ^ (w.length + 1))]
    have hcongr :
        (∑ w ∈ Computability.stringsOfLength n, (3 : ℝ≥0∞)⁻¹ ^ (w.length + 1)) =
          ∑ _w ∈ Computability.stringsOfLength n, (3 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
      Finset.sum_congr rfl fun w hw ↦ by rw [Computability.mem_stringsOfLength.mp hw]
    rw [hcongr, Finset.sum_const, Computability.card_stringsOfLength, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ', mul_pow, mul_left_comm]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [tsum_congr hlevel]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ := by
    have hone : (1 : ℝ≥0∞) = (3 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
      calc (1 : ℝ≥0∞) = (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ :=
            (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
        _ = (1 + 2) * (3 : ℝ≥0∞)⁻¹ := by norm_num
        _ = (3 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by rw [add_mul, one_mul]
    rw [hone]
    exact ENNReal.add_sub_cancel_right (by finiteness)
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The geometric binary-word probability mass function `geometricWordPMF` is summable in `ℝ`. -/
theorem summable_geometricWordPMF : Summable geometricWordPMF := by
  let f : List Bool → ℝ≥0 := fun w ↦ (3 : ℝ≥0)⁻¹ ^ (w.length + 1)
  have hcoe : (fun w : List Bool ↦ (f w : ℝ≥0∞)) =
      fun w : List Bool ↦ (3 : ℝ≥0∞)⁻¹ ^ (w.length + 1) := by
    ext w
    dsimp only [f]
    rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have hsum : Summable f :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by rw [hcoe, tsum_ennreal_geometricWordPMF]; simp)
  have hreal : (fun w : List Bool ↦ ((f w : ℝ≥0) : ℝ)) = geometricWordPMF := by
    ext w
    dsimp only [f]
    rw [geometricWordPMF_def, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  rwa [← hreal, NNReal.summable_coe]

/-- The geometric binary-word probability mass function `geometricWordPMF` sums to `1` over all
finite binary words `List Bool`. -/
theorem tsum_geometricWordPMF : ∑' w : List Bool, geometricWordPMF w = 1 := by
  have hne : ∀ w : List Bool, (3 : ℝ≥0∞)⁻¹ ^ (w.length + 1) ≠ ∞ :=
    fun w ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  have h := congr_arg ENNReal.toReal tsum_ennreal_geometricWordPMF
  rw [ENNReal.tsum_toReal_eq hne, ENNReal.toReal_one] at h
  simpa [geometricWordPMF, ENNReal.toReal_pow] using h

/-- Under the normalized positive distribution `geometricWordPMF`, the coarse-grained algorithmic
entropy difference
`algorithmicEntropy geometricWordPMF [true] - algorithmicEntropy geometricWordPMF []`
does not equal the expression with the reversed sign on the coarse-grained measure log-ratio. -/
theorem erratum_env_entropy_flow_sign :
    algorithmicEntropy geometricWordPMF [true] - algorithmicEntropy geometricWordPMF [] ≠
      ((Computability.prefixComplexity [true] : ℝ) - (Computability.prefixComplexity [] : ℝ)) +
        (Real.logb 2 (geometricWordPMF []) - Real.logb 2 (geometricWordPMF [true])) := by
  intro h
  rw [algorithmicEntropy_sub_eq_add] at h
  have hlog : Real.logb 2 (geometricWordPMF []) = Real.logb 2 (geometricWordPMF [true]) := by
    linarith
  have hval : geometricWordPMF [] = geometricWordPMF [true] := by
    have h1 := Real.rpow_logb zero_lt_two one_lt_two.ne' (geometricWordPMF_pos [])
    have h2 := Real.rpow_logb zero_lt_two one_lt_two.ne' (geometricWordPMF_pos [true])
    rw [← h1, ← h2, hlog]
  norm_num [geometricWordPMF] at hval

end EntropyFlowSign

section LogInvDeltaSign

/-- For any probability threshold `δ : ℝ` with `0 < δ` and `δ < 1`, both `-Real.logb 2 (1 / δ)`
and `-Real.log (1 / δ)` are strictly negative. -/
theorem erratum_neg_log_inv_delta_sign {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    -Real.logb 2 (1 / δ) < 0 ∧ -Real.log (1 / δ) < 0 := by
  have hinv : 1 < 1 / δ := one_lt_one_div hδ₀ hδ₁
  exact ⟨neg_lt_zero.mpr (Real.logb_pos one_lt_two hinv), neg_lt_zero.mpr (Real.log_pos hinv)⟩

end LogInvDeltaSign

section ExtendedBoundsCounterexamples

/-- For every threshold `M : ℕ` and auxiliary binary word `y : List Bool`, there exists a binary
word `x : List Bool` whose conditional prefix-free Kolmogorov complexity given `y` is at least
`M`. -/
theorem exists_prefixComplexityCond_ge (M : ℕ) (y : List Bool) :
    ∃ x : List Bool, M ≤ Computability.prefixComplexityCond x y := by
  obtain ⟨c, hc⟩ :=
    Computability.plainComplexityCond_le_of_isPlainMachine
      Computability.isPlainMachine_univPrefixMachine
  obtain ⟨x, _, hx⟩ := Computability.exists_length_eq_and_le_plainComplexityCond (M + c) y
  obtain ⟨p, hplen, hp⟩ := Computability.exists_prog_prefixComplexityCond x y
  have hle := hc p x y hp
  rw [hplen] at hle
  exact ⟨x, by omega⟩

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa using Real.log_le_log zero_lt_two hexp

private lemma printed_bound_neg_of_two_le {x y : List Bool}
    (hx : 2 ≤ Computability.prefixComplexityCond x y) :
    (1 / (1 : ℝ)) * (Real.logb 2 (1 / (1 : ℝ)) - (Computability.prefixComplexityCond x y : ℝ)) +
        Real.logb 2 (1 / (1 / 2 : ℝ)) ≤ -1 ∧
      (1 / (1 : ℝ)) * (Real.log (1 / (1 : ℝ)) - (Computability.prefixComplexityCond x y : ℝ)) +
        Real.log (1 / (1 / 2 : ℝ)) ≤ -1 := by
  have hx_real : (2 : ℝ) ≤ (Computability.prefixComplexityCond x y : ℝ) := by
    exact_mod_cast hx
  have hlogb2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one
  refine ⟨?_, ?_⟩
  · norm_num [hlogb2]
    linarith
  · norm_num
    linarith

/-- Counterexample to the printed extended algorithmic efficiency inequality on an active
one-task intelligent system with a deterministic transition `x ↦ []` of probability `p = 1` and
threshold `δ = 1 / 2`: for a high-complexity initial word `x` (`2 ≤ K(x | [])`), both the base-`2`
and natural-logarithm forms of the printed upper bound are at most `-1 < 0` and strictly below the
positive intelligence-per-watt ratio `I / P`. -/
theorem erratum_extended_alg_bound_counterexample :
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let perf : Fin 1 → ℝ := fun _ ↦ 1
    let I : ℝ := finiteTaskIntelligence w perf
    let N : ℝ := 1
    let F : ℝ := 1
    let kB : ℝ := 1
    let T : ℝ := 1
    let τ : ℝ := 1
    let α : ℝ := 2
    let E : ℝ := overheadEnergy F N (landauerConst kB T)
    let P : ℝ := powerOfEnergy E τ
    let y : List Bool := []
    let δ : ℝ := 1 / 2
    let p : ℝ := 1
    ∃ x : List Bool,
      2 ≤ Computability.prefixComplexityCond x y ∧
        0 < I ∧ I ≤ α * N ∧ 0 < E ∧ 0 < P ∧ 0 < I / P ∧
        0 < δ ∧ δ < 1 ∧ 0 < p ∧ p ≤ 1 ∧ 1 - δ ≤ (1 : ℝ) ∧
        (1 / τ) * (Real.logb 2 (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.logb 2 (1 / δ) ≤ -1 ∧
        (1 / τ) * (Real.log (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.log (1 / δ) ≤ -1 ∧
        (1 / τ) * (Real.logb 2 (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.logb 2 (1 / δ) < I / P ∧
        (1 / τ) * (Real.log (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.log (1 / δ) < I / P := by
  intro w perf I N F kB T τ α E P y δ p
  obtain ⟨x, hx⟩ := exists_prefixComplexityCond_ge 2 y
  have hI_eq : I = 1 := by simp [I, w, perf]
  have hI_pos : 0 < I := by linarith
  have hI_le : I ≤ α * N := by norm_num [hI_eq, α, N]
  have hE_eq : E = Real.log 2 := by
    simp [E, overheadEnergy_def, landauerConst_def, F, N, kB, T]
  have hE_pos : 0 < E := by rw [hE_eq]; exact Real.log_pos one_lt_two
  have hP_eq : P = Real.log 2 := by simp [P, powerOfEnergy_def, hE_eq, τ]
  have hP_pos : 0 < P := by rw [hP_eq]; exact Real.log_pos one_lt_two
  have hIP_pos : 0 < I / P := div_pos hI_pos hP_pos
  obtain ⟨hb2, hnat⟩ := printed_bound_neg_of_two_le hx
  refine ⟨x, hx, hI_pos, hI_le, hE_pos, hP_pos, hIP_pos,
    by norm_num [δ], by norm_num [δ], by norm_num [p], by norm_num [p], by norm_num [δ],
    hb2, hnat, ?_, ?_⟩
  · dsimp only [τ, p, δ]
    linarith
  · dsimp only [τ, p, δ]
    linarith

/-- Counterexample to the printed structural adaptivity efficiency inequality on a concrete
reconfiguration `s₁ = x ↦ s₂ = []` of deterministic probability `p = 1` at threshold `δ = 1 / 2`:
with `2 ≤ K(s₁ | s₂)`, `ΔI = 1 > 0`, and `ΔE = Real.log 2 > 0`, both the base-`2` and
natural-logarithm forms of the printed upper bound are at most `-1 < 0` and strictly below
`ΔI / ΔE`. -/
theorem erratum_adaptivity_bound_counterexample :
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let perf₁ : Fin 1 → ℝ := fun _ ↦ 0
    let perf₂ : Fin 1 → ℝ := fun _ ↦ 1
    let ΔI : ℝ := finiteTaskIntelligence w perf₂ - finiteTaskIntelligence w perf₁
    let ΔE : ℝ := overheadEnergy 1 1 (landauerConst 1 1)
    let τ : ℝ := 1
    let s₂ : List Bool := []
    let δ : ℝ := 1 / 2
    let p : ℝ := 1
    ∃ s₁ : List Bool,
      2 ≤ Computability.prefixComplexityCond s₁ s₂ ∧
        0 < ΔI ∧ 0 < ΔE ∧ 0 < ΔI / ΔE ∧
        0 < δ ∧ δ < 1 ∧ 0 < p ∧ p ≤ 1 ∧ 1 - δ ≤ (1 : ℝ) ∧
        (1 / τ) * (Real.logb 2 (1 / p) - (Computability.prefixComplexityCond s₁ s₂ : ℝ)) +
          Real.logb 2 (1 / δ) ≤ -1 ∧
        (1 / τ) * (Real.log (1 / p) - (Computability.prefixComplexityCond s₁ s₂ : ℝ)) +
          Real.log (1 / δ) ≤ -1 ∧
        (1 / τ) * (Real.logb 2 (1 / p) - (Computability.prefixComplexityCond s₁ s₂ : ℝ)) +
          Real.logb 2 (1 / δ) < ΔI / ΔE ∧
        (1 / τ) * (Real.log (1 / p) - (Computability.prefixComplexityCond s₁ s₂ : ℝ)) +
          Real.log (1 / δ) < ΔI / ΔE := by
  intro w perf₁ perf₂ ΔI ΔE τ s₂ δ p
  obtain ⟨s₁, hs₁⟩ := exists_prefixComplexityCond_ge 2 s₂
  have hΔI_eq : ΔI = 1 := by simp [ΔI, w, perf₁, perf₂]
  have hΔI_pos : 0 < ΔI := by linarith
  have hΔE_eq : ΔE = Real.log 2 := by simp [ΔE, overheadEnergy_def, landauerConst_def]
  have hΔE_pos : 0 < ΔE := by rw [hΔE_eq]; exact Real.log_pos one_lt_two
  have hratio_pos : 0 < ΔI / ΔE := div_pos hΔI_pos hΔE_pos
  obtain ⟨hb2, hnat⟩ := printed_bound_neg_of_two_le hs₁
  refine ⟨s₁, hs₁, hΔI_pos, hΔE_pos, hratio_pos,
    by norm_num [δ], by norm_num [δ], by norm_num [p], by norm_num [p], by norm_num [δ],
    hb2, hnat, ?_, ?_⟩
  · dsimp only [τ, p, δ]
    linarith
  · dsimp only [τ, p, δ]
    linarith

/-- Combined counterexample showing that on an active one-task intelligent system with a
high-complexity state `x` (`2 ≤ K(x | [])`), deterministic transition probability `p = 1`, and
threshold `δ = 1 / 2`, both the printed algorithmic intelligence-per-watt bound and the printed
structural adaptivity bound are at most `-1 < 0` and strictly below `I / P` and `ΔI / E`. -/
theorem erratum_extended_bounds_counterexample :
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let perf₀ : Fin 1 → ℝ := fun _ ↦ 0
    let perf : Fin 1 → ℝ := fun _ ↦ 1
    let I : ℝ := finiteTaskIntelligence w perf
    let ΔI : ℝ := finiteTaskIntelligence w perf - finiteTaskIntelligence w perf₀
    let N : ℝ := 1
    let F : ℝ := 1
    let kB : ℝ := 1
    let T : ℝ := 1
    let τ : ℝ := 1
    let α : ℝ := 2
    let E : ℝ := overheadEnergy F N (landauerConst kB T)
    let P : ℝ := powerOfEnergy E τ
    let y : List Bool := []
    let δ : ℝ := 1 / 2
    let p : ℝ := 1
    ∃ x : List Bool,
      2 ≤ Computability.prefixComplexityCond x y ∧
        0 < I ∧ I ≤ α * N ∧ 0 < E ∧ 0 < P ∧ 0 < I / P ∧ 0 < ΔI ∧ 0 < ΔI / E ∧
        (1 / τ) * (Real.logb 2 (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.logb 2 (1 / δ) ≤ -1 ∧
        (1 / τ) * (Real.log (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.log (1 / δ) ≤ -1 ∧
        (1 / τ) * (Real.logb 2 (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.logb 2 (1 / δ) < I / P ∧
        (1 / τ) * (Real.log (1 / p) - (Computability.prefixComplexityCond x y : ℝ)) +
          Real.log (1 / δ) < ΔI / E := by
  intro w perf₀ perf I ΔI N F kB T τ α E P y δ p
  obtain ⟨x, hx, hI_pos, hI_le, hE_pos, hP_pos, hIP_pos, _, _, _, _, _, hb2, hnat, hlt_IP, _⟩ :=
    erratum_extended_alg_bound_counterexample
  have hΔI_eq : ΔI = 1 := by simp [ΔI, w, perf₀, perf]
  have hΔI_pos : 0 < ΔI := by linarith
  have hΔIE_pos : 0 < ΔI / E := div_pos hΔI_pos hE_pos
  refine ⟨x, hx, hI_pos, hI_le, hE_pos, hP_pos, hIP_pos, hΔI_pos, hΔIE_pos, hb2, hnat, hlt_IP, ?_⟩
  dsimp only [τ, p, δ]
  linarith

end ExtendedBoundsCounterexamples

end Papers.arxiv_2504_05328

end
